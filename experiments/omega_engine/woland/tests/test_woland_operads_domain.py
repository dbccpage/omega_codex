"""T-W-022-002 operad substitution order, colour, and the audit split.

Calls the existing planar substitution kernel. AuthorityEffect: None.
"""

from __future__ import annotations

import sys
import types
from pathlib import Path

import pytest

MOSCOW = Path(__file__).resolve().parents[1]
ROOT = Path(__file__).resolve().parents[4]
OPERADS = ROOT / "omega_engine" / "moscow" / "operads"
OPERATIONS = ROOT / "omega_engine_operations"


def _package(name: str, directory: Path) -> types.ModuleType:
    module = types.ModuleType(name)
    module.__path__ = [str(directory)]
    module.__package__ = name
    module.__file__ = str(directory / "__init__.py")
    sys.modules[name] = module
    return module


def _mount_packages() -> None:
    """Load operad domain modules without running relocated package initializers."""
    _package("omega_engine_operads", OPERADS)
    _package("omega_engine.moscow.operads.domain", OPERADS / "domain")
    _package("omega_engine_operations", OPERATIONS)
    _package("omega_engine_operations.domain", OPERATIONS / "domain")
    _package("omega_engine_operations.domain.rop", OPERATIONS / "domain" / "rop")


_mount_packages()

from omega_engine.moscow.operads.domain.planar_substitution import (  # noqa: E402
    OperadOperation,
    PortColour,
    associativity_witness,
    erase,
    is_admissible,
    parse_port,
    refines,
    substitute,
)


def test_t_w022_002_operad_substitution_order_colour_audit_split() -> None:
    hype = parse_port("Audit.hype_hits").unwrap()
    verdict = parse_port("Audit.verdict").unwrap()
    assert hype.raw == "Audit.hype_hits"
    assert verdict.raw == "Audit.verdict"
    assert hype.raw != verdict.raw
    assert hype.subcolour != verdict.subcolour
    assert erase(hype).unwrap() == erase(verdict).unwrap() == "Audit"
    assert erase("Audit.hype_hits").unwrap() != "Audit.verdict"
    assert refines("Audit.hype_hits", "Audit") is True
    assert refines("Audit.verdict", "Audit") is True
    assert refines("Audit.hype_hits", "Audit.verdict") is False
    assert hype.authority_effect == "None"
    assert verdict.authority_effect == "None"
    with pytest.raises(ValueError, match="authority_effect"):
        PortColour(base="Audit", subcolour="Audit.hype_hits", authority_effect="EvidenceOnly")

    outer = OperadOperation(
        "join",
        ("Paper", "Audit.hype_hits", "Ledger"),
        "Audit.verdict",
    )
    scan = OperadOperation("scan", ("Code", "Proof"), "Audit.hype_hits")
    composed = substitute(outer, 1, scan)
    assert composed.is_ok
    assert composed.unwrap().source_colours == ("Paper", "Code", "Proof", "Ledger")
    assert composed.unwrap().target_colour == "Audit.verdict"

    phi = OperadOperation("phi", ("Code", "Audit.hype_hits"), "Audit.hype_hits")
    psi = OperadOperation("psi", ("Proof",), "Code")
    witness = associativity_witness(outer, 1, phi, 0, psi)
    assert witness.is_ok
    assert witness.unwrap().source_colours == (
        "Paper",
        "Proof",
        "Audit.hype_hits",
        "Ledger",
    )
    assert witness.unwrap().target_colour == "Audit.verdict"

    closed = substitute(outer, outer.arity, scan)
    assert closed.is_err
    assert closed.error.code == "INDEX_OUT_OF_RANGE"
    assert is_admissible(outer, outer.arity, scan) is False
    with pytest.raises(ValueError, match="cannot unwrap Err"):
        closed.unwrap()

    mismatch = substitute(
        OperadOperation("expect_code", ("Code",), "Receipt"),
        0,
        OperadOperation("emit_paper", ("Paper",), "Paper"),
    )
    assert mismatch.is_err
    assert mismatch.error.code == "COLOUR_MISMATCH"
    assert is_admissible(
        OperadOperation("expect_code", ("Code",), "Receipt"),
        0,
        OperadOperation("emit_paper", ("Paper",), "Paper"),
    ) is False

    collapsed = substitute(
        OperadOperation("collapse", ("Audit.verdict",), "Receipt"),
        0,
        OperadOperation("hits", ("Paper",), "Audit.hype_hits"),
    )
    assert collapsed.is_err
    assert collapsed.error.code == "COLOUR_MISMATCH"
    assert is_admissible(
        OperadOperation("collapse", ("Audit.verdict",), "Receipt"),
        0,
        OperadOperation("hits", ("Paper",), "Audit.hype_hits"),
    ) is False

    kept = substitute(
        OperadOperation("keep", ("Paper", "Audit.hype_hits"), "Audit.hype_hits"),
        1,
        scan,
    ).unwrap()
    assert kept.source_colours == ("Paper", "Code", "Proof")
    assert kept.target_colour == "Audit.hype_hits"
    assert kept.target_colour != "Audit.verdict"
    receipt = kept.to_receipt("t-w022-002")
    assert receipt["authority_effect"] == "None"
    assert receipt["target_colour"] == "Audit.hype_hits"
