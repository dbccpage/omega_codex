"""Phase 1 foundation tests for the gr_l1 Clean Architecture package.

Verifies:
1. AST inward dependency purity in gr_l1.domain (no outer or legacy imports).
2. ROP Ok / Err / DomainError monadic behavior and exact-type VO equality.
3. Resolution of typing.get_type_hints() on F821-remediated code/ targets.
4. Stdlib `code` module non-shadowing under pyproject.toml pythonpath.

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
import code as stdlib_code
import typing
from pathlib import Path

from gr_l1.domain.result import DomainError, Err, Ok, Result
from gr_l1.domain.cochain.network import Network
from gr_l1.domain.regge.monte_carlo import analytical_boltzmann_distribution

FORBIDDEN_DOMAIN_ROOTS = frozenset(
    {
        "scipy",
        "matplotlib",
        "subprocess",
        "requests",
        "universe_anomalonica",
        "anomalon_core",
        "anomalon_kernel",
        "codaq",
    }
)


def test_gr_l1_domain_has_zero_outer_dependencies() -> None:
    domain_root = Path(__file__).resolve().parents[2] / "src" / "gr_l1" / "domain"
    py_files = sorted(domain_root.rglob("*.py"))
    assert len(py_files) >= 3

    violations: list[str] = []
    for path in py_files:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    top = alias.name.split(".")[0]
                    if top in FORBIDDEN_DOMAIN_ROOTS:
                        violations.append(f"{path.name}:{node.lineno}: import {alias.name}")
            elif isinstance(node, ast.ImportFrom) and node.module:
                parts = node.module.split(".")
                if parts[0] in FORBIDDEN_DOMAIN_ROOTS or (
                    len(parts) >= 2
                    and parts[0] == "gr_l1"
                    and parts[1] in {"application", "infrastructure", "entrypoints"}
                ):
                    violations.append(f"{path.name}:{node.lineno}: from {node.module}")
    assert violations == []


def test_rop_result_combinators_and_exact_type_equality() -> None:
    class SubDomainError(DomainError):
        pass

    err_a = DomainError(code="INVALID", message="bad input")
    err_sub = SubDomainError(code="INVALID", message="bad input")
    assert err_a != err_sub
    assert err_a != ("INVALID", "bad input")

    ok_res: Result[int, DomainError] = Ok(3)
    mapped = ok_res.map(lambda x: x * 2)
    assert mapped.is_ok()
    assert not mapped.is_err()
    assert not mapped.is_refusal()
    assert mapped == Ok(6)

    chained = mapped.and_then(lambda x: Err(err_a, refusal=True) if x > 5 else Ok(x))
    assert chained.is_err()
    assert chained.is_refusal()
    assert chained == Err(err_a, refusal=True)


def test_remediated_f821_type_hints_resolve() -> None:
    network_hints = typing.get_type_hints(Network)
    boltzmann_hints = typing.get_type_hints(analytical_boltzmann_distribution)
    assert "faces" in network_hints
    assert "tetrahedra" in network_hints
    assert "k_range" in boltzmann_hints


def test_stdlib_code_module_not_shadowed() -> None:
    assert hasattr(stdlib_code, "InteractiveConsole")

