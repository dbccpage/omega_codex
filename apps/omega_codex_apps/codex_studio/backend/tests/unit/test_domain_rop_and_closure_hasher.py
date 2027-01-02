"""Unit tests for ROP Result/Refusal, domain value objects, and transitive closure hashing."""

from __future__ import annotations

import hashlib

import pytest

from omega_engine_applications.omega_codex_apps.codex_studio.backend.application import VerifySchemaInvariantsUseCase
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.models import (
    ClosureDigest,
    ClosureInput,
    DagId,
    KwikNodeView,
    ReadinessColor,
    SchemaInvariantReport,
    Sha256Digest,
    StageKey,
)
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.rop import (
    Err,
    Ok,
    Refusal,
    Result,
    StudioErrorCode,
    sequence,
    traverse,
)
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.services import compute_transitive_closures


def _hex(seed: str) -> str:
    return hashlib.sha256(seed.encode("utf-8")).hexdigest()


def test_result_disallows_direct_instantiation_and_supports_combinators() -> None:
    with pytest.raises(TypeError):
        Result()  # type: ignore[abstract]

    ok = Ok(10).map(lambda x: x + 5).and_then(lambda x: Ok(x * 2))
    assert ok.is_ok and not ok.is_err
    assert ok.unwrap() == 30

    refusal = Refusal(StudioErrorCode.INVALID_DAG_ID, "bad node", subject="bad")
    err: Result[int, Refusal] = Err(refusal)
    assert err.is_err and not err.is_ok
    assert err.unwrap_err() == refusal
    assert err.recover(lambda _e: -1) == -1

    assert sequence([Ok(1), Ok(2), Ok(3)]).unwrap() == (1, 2, 3)
    assert traverse(["a", "bb"], lambda s: Ok(len(s))).unwrap() == (1, 2)
    halted = traverse(["ok", "bad"], lambda s: Err(refusal) if s == "bad" else Ok(s))
    assert halted.is_err and halted.unwrap_err() == refusal


def test_value_objects_enforce_strict_int_and_single_quantum_stage() -> None:
    assert StageKey.S09_FINITE_PHYSICS_QUANTUM == "s09_finite_physics_quantum"
    assert DagId.parse("bad..id").is_err
    assert DagId.parse("stage9.born_rule").unwrap().value == "stage9.born_rule"
    assert Sha256Digest.parse("A" * 64).is_err

    with pytest.raises(ValueError, match="non-negative int"):
        ClosureDigest(
            artifact_id="a1",
            content_sha256=Sha256Digest(_hex("c")),
            closure_sha256=Sha256Digest(_hex("cl")),
            toolchain_sha256=Sha256Digest(_hex("t")),
            dependency_count=True,  # type: ignore[arg-type]
        )

    with pytest.raises(ValueError, match="non-negative int"):
        KwikNodeView(
            dag_id="n1",
            stage_key="s09_finite_physics_quantum",
            bucket_code="B1",
            readiness_color=ReadinessColor.GREEN,
            statement="ok",
            proof_anchor_count=1,
            fresh_receipt_count=False,  # type: ignore[arg-type]
            stale_receipt_count=0,
        )


def test_transitive_closure_propagates_upstream_changes_and_refuses_cycles() -> None:
    toolchain = _hex("lean-4.12")
    root_in = ClosureInput("art.root", Sha256Digest(_hex("root-v1")), (), ("term.01",))
    child_in = ClosureInput("art.child", Sha256Digest(_hex("child-v1")), ("art.root",), ("term.02",))

    d1 = compute_transitive_closures({"art.root": root_in, "art.child": child_in}, toolchain).unwrap()
    root_v2 = ClosureInput("art.root", Sha256Digest(_hex("root-v2")), (), ("term.01",))
    d2 = compute_transitive_closures({"art.root": root_v2, "art.child": child_in}, toolchain).unwrap()

    assert d1["art.child"].dependency_count == 1
    assert d1["art.root"].closure_sha256 != d2["art.root"].closure_sha256
    assert d1["art.child"].closure_sha256 != d2["art.child"].closure_sha256

    cyclic = {
        "a": ClosureInput("a", Sha256Digest(_hex("a")), ("b",)),
        "b": ClosureInput("b", Sha256Digest(_hex("b")), ("a",)),
    }
    cycle_res = compute_transitive_closures(cyclic, toolchain)
    assert cycle_res.is_err
    assert cycle_res.unwrap_err().code is StudioErrorCode.CYCLE_DETECTED

    missing_res = compute_transitive_closures({"a": ClosureInput("a", Sha256Digest(_hex("a")), ("ghost",))}, toolchain)
    assert missing_res.is_err
    assert missing_res.unwrap_err().code is StudioErrorCode.MISSING_DEPENDENCY


def test_verify_schema_invariants_use_case_refuses_nullable_or_trigger_violations() -> None:
    class _FakeBadPort:
        def audit_schema_invariants(self) -> Result[SchemaInvariantReport, Refusal]:
            return Ok(
                SchemaInvariantReport(
                    schema_name="codex_studio",
                    nullable_base_column_count=2,
                    array_column_count=1,
                    trigger_count=1,
                    base_table_count=10,
                    view_count=5,
                    partition_count=5,
                    passed=False,
                    violations=("Found 2 nullable base columns",),
                )
            )

    res = VerifySchemaInvariantsUseCase(_FakeBadPort()).run()
    assert res.is_err
    assert res.unwrap_err().code is StudioErrorCode.SCHEMA_INVARIANT_VIOLATION
