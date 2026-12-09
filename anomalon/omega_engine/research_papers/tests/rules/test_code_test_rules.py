"""Tests for Python code and test rules with mutation injection and recovery."""

from anomalon.omega_engine.research_papers.domain.rules.base_rule import PaperContext
from anomalon.omega_engine.research_papers.domain.rules.code_test_rules import (
    NoNotebookClientsInPytestRule,
    PythonTestLocationRule,
    StrictMypyConfigRule,
)


def _make_valid_code_context() -> PaperContext:
    pyproject = """
[project]
name = "test-pkg"
version = "0.1.0"

[tool.mypy]
mypy_path = ["code"]
strict = true

[[tool.mypy.overrides]]
module = "untyped_dep"
ignore_missing_imports = true
"""
    return PaperContext.from_dict({
        "pyproject.toml": pyproject,
        "code/core.py": "def add(a: int, b: int) -> int: return a + b\n",
        "code/test_core.py": "from .core import add\ndef test_add(): assert add(1, 2) == 3\n",
    })


def test_test_location_mutations_and_recovery() -> None:
    rule = PythonTestLocationRule()
    ctx = _make_valid_code_context()
    assert rule.evaluate(ctx).passed

    # Mutation: test file placed directly in repo root
    mutated = ctx.with_mutation("test_root.py", "def test_fail(): pass\n")
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("outside canonical code/ tree" in f.message for f in res.findings)

    # Recovery
    recovered = mutated.without_file("test_root.py")
    assert rule.evaluate(recovered).passed


def test_strict_mypy_mutations_and_recovery() -> None:
    rule = StrictMypyConfigRule()
    ctx = _make_valid_code_context()
    assert rule.evaluate(ctx).passed

    # Mutation: blanket ignore_missing_imports = true under [tool.mypy]
    bad_pyproject = """
[tool.mypy]
mypy_path = ["code"]
ignore_missing_imports = true
"""
    mutated = ctx.with_mutation("pyproject.toml", bad_pyproject)
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("Global ignore_missing_imports = true found" in f.message for f in res.findings)

    # Recovery
    assert rule.evaluate(ctx).passed


def test_no_notebook_clients_in_pytest_mutations_and_recovery() -> None:
    rule = NoNotebookClientsInPytestRule()
    ctx = _make_valid_code_context()
    assert rule.evaluate(ctx).passed

    # Mutation: direct import of nbclient in test file
    bad_test = "import nbclient\ndef test_nb(): pass\n"
    mutated = ctx.with_mutation("code/test_core.py", bad_test)
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("Illegal direct import of nbclient" in f.message for f in res.findings)

    # Recovery
    assert rule.evaluate(ctx).passed
