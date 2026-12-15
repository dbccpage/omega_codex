"""Tests for Sentinel latches — Tier 0 AST-based enforcement."""
from __future__ import annotations

from anomalon_kernel.domain.invariants.bedrock_genesis import bootstrap_genesis
from anomalon_kernel.domain.invariants.latches.sentinel_latches import (
    floats_on_grid,
    no_global_mutable,
    run_sentinel_suite,
)


class TestNoGlobalMutable:
    def test_clean_code(self) -> None:
        code = "PI = 3.14\nMAX_N = 100\n"
        assert no_global_mutable(code).passed

    def test_module_level_mutable(self) -> None:
        code = "state = []\n"
        assert not no_global_mutable(code).passed

    def test_mixed_case_forbidden(self) -> None:
        code = "myVar = 42\n"
        assert not no_global_mutable(code).passed

    def test_uppercase_constant_allowed(self) -> None:
        code = "MAX_SIZE = 1024\nPI_APPROX = 3\n"
        assert no_global_mutable(code).passed

    def test_augmented_assign_mutable(self) -> None:
        code = "count = 0\ncount += 1\n"
        assert not no_global_mutable(code).passed

    def test_function_def_allowed(self) -> None:
        """Function definitions are not assignments."""
        code = "def foo():\n    x = 1\n    return x\n"
        assert no_global_mutable(code).passed

    def test_class_def_allowed(self) -> None:
        code = "class Foo:\n    pass\n"
        assert no_global_mutable(code).passed

    def test_syntax_error_fails(self) -> None:
        code = "def incomplete("
        assert not no_global_mutable(code).passed

    def test_empty_code_passes(self) -> None:
        assert no_global_mutable("").passed

    def test_annotated_mutable_forbidden(self) -> None:
        """ast.AnnAssign: ``state: list = []`` is module-level mutable."""
        code = "state: list = []\n"
        assert not no_global_mutable(code).passed

    def test_annotated_constant_allowed(self) -> None:
        """ast.AnnAssign: ``MAX_N: int = 100`` is upper-snake, allowed."""
        code = "MAX_N: int = 100\n"
        assert no_global_mutable(code).passed

    def test_annotated_no_value_allowed(self) -> None:
        """ast.AnnAssign without value (stub): ``x: int`` is harmless."""
        code = "x: int\n"
        assert no_global_mutable(code).passed


class TestFloatsOnGrid:
    def test_on_grid(self) -> None:
        code = "x = 0.002\ny = 0.001\n"
        assert floats_on_grid(code, 0.001).passed

    def test_off_grid(self) -> None:
        code = "x = 3.14159\n"
        assert not floats_on_grid(code, 0.001).passed

    def test_integer_floats_on_grid(self) -> None:
        code = "x = 1.0\ny = 2.0\n"
        assert floats_on_grid(code, 0.001).passed

    def test_zero_grid_fails(self) -> None:
        code = "x = 1.0\n"
        assert not floats_on_grid(code, 0.0).passed

    def test_no_floats_passes(self) -> None:
        code = "x = 42\n"
        assert floats_on_grid(code, 0.001).passed

    def test_syntax_error_fails(self) -> None:
        assert not floats_on_grid("def (", 0.001).passed


class TestSentinelSuiteIntegration:
    def test_clean_code_passes(self) -> None:
        g = bootstrap_genesis()
        result = {"code": "PI = 3.14\nMAX_N = 100\n"}
        proofs = run_sentinel_suite(result, g)
        assert proofs["SENTINEL_NO_GLOBAL_MUTABLE"] == "pass"
        # 3.14 / 0.001 = 3140.0 which is on grid
        assert proofs["SENTINEL_FLOAT_GRID"] == "pass"

    def test_mutable_global_fails(self) -> None:
        g = bootstrap_genesis()
        result = {"code": "state = []\nPI = 3.0\n"}
        proofs = run_sentinel_suite(result, g)
        assert proofs["SENTINEL_NO_GLOBAL_MUTABLE"] == "fail"

    def test_off_grid_float_fails(self) -> None:
        g = bootstrap_genesis()
        result = {"code": "PI = 3.14159265\n"}
        proofs = run_sentinel_suite(result, g)
        # 3.14159265 / 0.001 is not an integer
        assert proofs["SENTINEL_FLOAT_GRID"] == "fail"

    def test_source_key_fallback(self) -> None:
        """Suite falls back to 'source' key."""
        g = bootstrap_genesis()
        result = {"source": "MAX = 10\n"}
        proofs = run_sentinel_suite(result, g)
        assert proofs["SENTINEL_NO_GLOBAL_MUTABLE"] == "pass"
