"""Recurrence tests for the PR #22 post-merge review of receipt_verifiers.py.

A source-hash match must never be reported as verified proofs; authority fields are
checked before schema dispatch; malformed axiom lists are refused, not raised.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import pytest

from wdp.core import RefusalCode
from wdp.standalone_calculi import verify_lean_receipt_json


def _bound_receipt(tmp_path: Path, source: str, deps: dict, **extra) -> Path:
    src_rel = "lean4/Probe/Fake.lean"
    src = tmp_path / src_rel
    src.parent.mkdir(parents=True, exist_ok=True)
    src.write_text(source, encoding="utf-8")
    body = {
        "verified": True,
        "source": src_rel,
        "source_sha256": hashlib.sha256(src.read_bytes()).hexdigest(),
        "theorems_checked": len(deps),
        "allowed_axioms": ["propext", "Quot.sound"],
        "dependencies": deps,
    }
    body.update(extra)
    receipt = tmp_path / "docs" / "fake_verification.json"
    receipt.parent.mkdir(parents=True, exist_ok=True)
    receipt.write_text(json.dumps(body), encoding="utf-8")
    return receipt


ILL_TYPED = "namespace Fake\ntheorem noProof : False := True.intro\nend Fake\n"


def test_ill_typed_proof_is_not_reported_verified(tmp_path: Path) -> None:
    receipt = _bound_receipt(tmp_path, ILL_TYPED, {"Fake.noProof": []})
    res = verify_lean_receipt_json(receipt, repo_root=tmp_path)
    # Integrity holds (the bytes match) but no theorem is reported verified.
    assert res.is_ok
    assert res.value.evidence == "source_integrity"
    assert res.value.theorems_verified == ()
    assert "Fake.noProof" in res.value.declared_theorems


def test_ill_typed_proof_refused_when_bound_to_lean(tmp_path: Path) -> None:
    receipt = _bound_receipt(tmp_path, ILL_TYPED, {"Fake.noProof": []})

    def failing_lean(module: str) -> dict:
        assert module == "Probe.Fake"
        raise RuntimeError("type mismatch: True.intro has type True but is expected to have type False")

    res = verify_lean_receipt_json(receipt, repo_root=tmp_path, lean_checker=failing_lean)
    assert not res.is_ok
    assert res.code == RefusalCode.CERTIFICATE_MISMATCH
    assert "Lean check failed" in res.message


def test_concealed_custom_axiom_is_refused(tmp_path: Path) -> None:
    source = (
        "namespace Fake\naxiom cheat : False\n"
        "theorem usesCheat : False := cheat\nend Fake\n"
    )
    receipt = _bound_receipt(tmp_path, source, {"Fake.usesCheat": []})
    res = verify_lean_receipt_json(receipt, repo_root=tmp_path)
    assert not res.is_ok
    assert res.code == RefusalCode.CERTIFICATE_MISMATCH
    assert "axiom" in res.message


def test_concealed_axiom_refused_by_lean_census(tmp_path: Path) -> None:
    """Even if the axiom came in through an import, the census must match the receipt."""
    receipt = _bound_receipt(tmp_path, "namespace Fake\ntheorem t : True := trivial\nend Fake\n", {"t": []})

    def census(module: str) -> dict:
        src = tmp_path / "lean4" / "Probe" / "Fake.lean"
        return {
            "verified": True,
            "source_sha256": hashlib.sha256(src.read_bytes()).hexdigest(),
            "dependencies": {"t": ["Imported.cheat"]},
        }

    res = verify_lean_receipt_json(receipt, repo_root=tmp_path, lean_checker=census)
    assert not res.is_ok
    assert "census" in res.message


def test_wrong_fully_qualified_name_is_refused(tmp_path: Path) -> None:
    source = "namespace Real\ntheorem answer : 2 + 2 = 4 := rfl\nend Real\n"
    receipt = _bound_receipt(tmp_path, source, {"Fake.answer": []})
    res = verify_lean_receipt_json(receipt, repo_root=tmp_path)
    assert not res.is_ok
    assert res.code == RefusalCode.CERTIFICATE_MISMATCH
    assert "Fake.answer" in res.message


def test_relative_and_qualified_names_still_match(tmp_path: Path) -> None:
    source = "namespace Real\ntheorem answer : 2 + 2 = 4 := rfl\nend Real\n"
    for key in ("answer", "Real.answer"):
        receipt = _bound_receipt(tmp_path, source, {key: []})
        res = verify_lean_receipt_json(receipt, repo_root=tmp_path)
        assert res.is_ok, res
        assert "Real.answer" in res.value.declared_theorems


def test_lean_checked_receipt_populates_theorems_verified(tmp_path: Path) -> None:
    source = "namespace Real\ntheorem answer : 2 + 2 = 4 := rfl\nend Real\n"
    receipt = _bound_receipt(tmp_path, source, {"answer": []}, toolchain="leanprover/lean4:v4.33.0")
    src = tmp_path / "lean4" / "Probe" / "Fake.lean"

    def census(module: str) -> dict:
        return {
            "verified": True,
            "source_sha256": hashlib.sha256(src.read_bytes()).hexdigest(),
            "toolchain": "leanprover/lean4:v4.33.0",
            "dependencies": {"answer": []},
        }

    res = verify_lean_receipt_json(receipt, repo_root=tmp_path, lean_checker=census)
    assert res.is_ok
    assert res.value.evidence == "lean_checked"
    assert "Real.answer" in res.value.theorems_verified

    def other_toolchain(module: str) -> dict:
        return dict(census(module), toolchain="leanprover/lean4:v4.0.0")

    res = verify_lean_receipt_json(receipt, repo_root=tmp_path, lean_checker=other_toolchain)
    assert not res.is_ok and "toolchain" in res.message


@pytest.mark.parametrize("value", ["Grant", "Read", None, ""])
def test_source_bound_receipt_with_non_none_authority_is_refused(tmp_path: Path, value) -> None:
    receipt = _bound_receipt(
        tmp_path,
        "namespace Real\ntheorem answer : 2 + 2 = 4 := rfl\nend Real\n",
        {"answer": []},
        authority_effect=value,
    )
    res = verify_lean_receipt_json(receipt, repo_root=tmp_path)
    assert not res.is_ok
    assert res.code == RefusalCode.SCOPE_VIOLATION


def test_source_bound_receipt_with_none_authority_is_accepted(tmp_path: Path) -> None:
    receipt = _bound_receipt(
        tmp_path,
        "namespace Real\ntheorem answer : 2 + 2 = 4 := rfl\nend Real\n",
        {"answer": []},
        authority_effect="None",
    )
    res = verify_lean_receipt_json(receipt, repo_root=tmp_path)
    assert res.is_ok and res.value.authority_effect_none is True


@pytest.mark.parametrize(
    "allowed, deps",
    [
        ([["propext"]], {"answer": []}),
        ([{"x": 1}], {"answer": []}),
        ("propext", {"answer": []}),
        (["propext"], {"answer": [["propext"]]}),
        (["propext"], {"answer": [{"a": 1}]}),
        (["propext"], {"answer": "propext"}),
        (["propext"], {"answer": ["propext", "propext"]}),
    ],
)
def test_malformed_axiom_lists_are_refused_not_raised(tmp_path: Path, allowed, deps) -> None:
    receipt = _bound_receipt(
        tmp_path,
        "namespace Real\ntheorem answer : 2 + 2 = 4 := rfl\nend Real\n",
        deps,
    )
    data = json.loads(receipt.read_text(encoding="utf-8"))
    data["allowed_axioms"] = allowed
    receipt.write_text(json.dumps(data), encoding="utf-8")
    res = verify_lean_receipt_json(receipt, repo_root=tmp_path)
    assert not res.is_ok
    assert res.code in (RefusalCode.INVALID_INPUT, RefusalCode.SCOPE_VIOLATION)


@pytest.mark.parametrize(
    "allowed, deps",
    [([["propext"]], {"a": []}), (["propext"], {"a": [["propext"]]}), (["propext"], {"a": "propext"}),
     (["propext"], ["a"])],
)
def test_po_receipt_file_malformed_axioms_refused_not_raised(tmp_path: Path, allowed, deps) -> None:
    from po.receipts import verify_lean_receipt_file

    receipt = _bound_receipt(tmp_path, "theorem a : True := trivial\n", {"a": []})
    data = json.loads(receipt.read_text(encoding="utf-8"))
    data["allowed_axioms"] = allowed
    data["dependencies"] = deps
    receipt.write_text(json.dumps(data), encoding="utf-8")
    res = verify_lean_receipt_file(receipt, tmp_path)
    assert not res.is_ok
