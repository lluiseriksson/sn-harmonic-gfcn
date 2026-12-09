import ast
from fractions import Fraction
from pathlib import Path
import tempfile

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
import verify_zero_float as vzf


def test_ast_zero_float_strict():
    """Verify scripts/verify_zero_float.py contains ZERO float literals, float() calls, or float modules."""
    src = (Path(__file__).resolve().parent.parent / "scripts" / "verify_zero_float.py").read_text()
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"float() call found at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name not in {"math", "numpy", "scipy", "mpmath"}
        if isinstance(node, ast.ImportFrom):
            assert node.module not in {"math", "numpy", "scipy", "mpmath"}


def test_s3_x28_full_exact_certificate():
    with tempfile.TemporaryDirectory() as td:
        exe = vzf.compile_c_scanner(Path(td))
        res = vzf.verify_s3_x28(exe)
        assert res["bound"] == Fraction(6999, 10000)
        assert res["bound"] < Fraction(7, 10)
        assert res["K0"] == 33
        assert res["min_H"] > 0
        assert res["tail_ratio"] < 1
        assert res["lifted"][5] == Fraction(2000, 2667) < Fraction(3, 4)
        assert res["lifted"][6] == Fraction(4445, 5668) < Fraction(11, 14)
        assert res["lifted"][7] == Fraction(17004, 21007) < Fraction(9, 11)
        assert res["lifted"][8] == Fraction(21007, 25344) < Fraction(5, 6)


def test_s3_f4_24_exhaustive():
    with tempfile.TemporaryDirectory() as td:
        exe = vzf.compile_c_scanner(Path(td))
        res = vzf.verify_f4_24(exe)
        assert res["exact_alpha"] == 17
        assert res["admissible_masks"] == 5808671


def test_exceptional_e7_and_e8_root_systems():
    r7 = vzf.verify_e7_63()
    r8 = vzf.verify_e8_120()
    assert r7["n_bases"] == 135 and r7["witness_alpha"] == 53
    assert r8["n_bases"] == 2025 and r8["srg"] == (120, 63, 30, 36)
    assert r8["witness_alpha"] == 98 and r8["upper_bound_alpha"] == 103
