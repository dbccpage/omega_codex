"""Strict protocol and negative-substitution tests for local CI v3."""

from __future__ import annotations

import hashlib
import inspect
import json
import subprocess
import sys
import types
from pathlib import Path
from typing import Any

import pytest
from pydantic import ValidationError

from anomalon.omega_engine.operations.domain import cicd as p
from anomalon.omega_engine.operations.entrypoints import (
    local_ci_receipt_verifier as entrypoint,
)
from anomalon.omega_engine.operations.infrastructure.cicd import local_ci_host as host
from anomalon.omega_engine.operations.infrastructure.cicd import serialization, storage
from anomalon.omega_engine.operations.use_cases.cicd import gate_resolution, receipt_verifier

_SOURCE = Path(entrypoint.__file__).resolve()
ROOT = Path(__file__).resolve().parents[3]

BASE = "1" * 40
HEAD = "2" * 40
NONCE = "3" * 64
BLOB = "4" * 40
CONTENT = "5" * 64


def _entry(path: str, *, present: bool = True) -> Any:
    return p.CandidateManifestEntryV1(
        path=path,
        blob_oid=BLOB if present else None,
        content_sha256=CONTENT if present else None,
    )


def _manifest(*paths: str) -> Any:
    entries = tuple(
        _entry(path) for path in sorted(paths, key=lambda item: item.encode())
    )
    return p.CanonicalCandidateManifestV1(
        base_oid=BASE,
        head_oid=HEAD,
        entries=entries,
    )


def _anchors(*, content_sha256: str = "6" * 64) -> tuple[Any, ...]:
    return (
        p.TrustedEvaluatorAnchorV1(
            name="local_ci_receipt_verifier",
            path="anomalon/omega_engine/operations/entrypoints/local_ci_receipt_verifier.py",
            blob_oid="7" * 40,
            content_sha256=content_sha256,
        ),
    )


def _invocation(manifest: Any | None = None, **updates: Any) -> Any:
    manifest = manifest or _manifest("src/lib.rs", "README.md")
    fields: dict[str, Any] = {
        "expected_head": HEAD,
        "observed_head_before": HEAD,
        "expected_main": BASE,
        "observed_main_before": BASE,
        "nonce": NONCE,
        "gate_catalog_sha256": serialization.canonical_gate_catalog_sha256(),
        "candidate_manifest": manifest,
        "evaluator_anchors": _anchors(),
    }
    fields.update(updates)
    return p.LocalCiInvocationV1(**fields)


def _result(
    gate: Any,
    manifest: Any,
    *,
    status: Any = None,
    detail: str = "measured pass",
) -> Any:
    status = status or p.GateStatus.PASS
    if status is p.GateStatus.PASS:
        exit_code = 0
    elif status is p.GateStatus.FAIL:
        exit_code = 1
    else:
        exit_code = None
    return gate_resolution.build_gate_result(
        gate,
        manifest,
        status=status,
        exit_code=exit_code,
        duration_ms=1,
        detail=detail,
    )


def _results(
    manifest: Any,
    *,
    statuses: dict[str, Any] | None = None,
) -> tuple[Any, ...]:
    statuses = statuses or {}
    return tuple(
        _result(gate, manifest, status=statuses.get(gate.gate_id))
        for gate in p.active_gate_specs()
    )


def _receipt(
    manifest: Any | None = None,
    *,
    statuses: dict[str, Any] | None = None,
) -> Any:
    manifest = manifest or _manifest("src/lib.rs", "README.md")
    return gate_resolution.build_local_ci_receipt(
        _invocation(manifest),
        observed_head_after=HEAD,
        observed_main_after=BASE,
        results=_results(manifest, statuses=statuses),
    )


def _verification_inputs(
    manifest: Any | None = None,
    *,
    anchors: tuple[Any, ...] | None = None,
    expected_results_sha256: str | None = None,
    **updates: Any,
) -> Any:
    manifest = manifest or _manifest("src/lib.rs", "README.md")
    expected_results_sha256 = (
        expected_results_sha256 or serialization.canonical_gate_results_sha256(_results(manifest))
    )
    fields: dict[str, Any] = {
        "observed_head_before": HEAD,
        "observed_head_after": HEAD,
        "observed_main_before": BASE,
        "observed_main_after": BASE,
        "expected_results_sha256": expected_results_sha256,
        "candidate_manifest": manifest,
        "evaluator_anchors": anchors or _anchors(),
    }
    fields.update(updates)
    return p.LocalCiVerificationInputsV1(**fields)


def _verify(receipt: Any, **updates: Any) -> Any:
    fields: dict[str, Any] = {
        "expected_head": HEAD,
        "expected_main": BASE,
        "nonce": NONCE,
        "verification_inputs": _verification_inputs(
            receipt.candidate_manifest,
            expected_results_sha256=receipt.results_sha256,
        ),
    }
    fields.update(updates)
    return receipt_verifier.verify_local_ci_receipt(receipt, **fields)


def _assert_error(code: Any, call: Any) -> None:
    with pytest.raises(p.LocalCiReceiptError) as caught:
        call()
    assert caught.value.code is code


def test_gate_catalog_has_unique_ids_and_existing_required_routes() -> None:
    ids = tuple(gate.gate_id for gate in p.GATE_CATALOG_V3)
    assert len(ids) == len(set(ids)) == 37
    required = tuple(
        gate
        for gate in p.GATE_CATALOG_V3
        if gate.disposition is p.GateDisposition.REQUIRED
    )
    assert len(required) == 15
    python_required = required[1]
    assert (ROOT / python_required.route.entrypoint).is_file()
    assert required[0].route.tool_id == "rustfmt"


def test_trusted_evaluator_anchor_public_model_name_is_exact() -> None:
    anchor = _anchors()[0]
    assert type(anchor) is p.TrustedEvaluatorAnchorV1
    assert p.EvaluatorAnchorV1 is p.TrustedEvaluatorAnchorV1
    assert "TrustedEvaluatorAnchorV1" in p.__all__


def _assert_candidate_manifest_blob_oid_length_refused(length: int) -> None:
    with pytest.raises(ValidationError, match="exactly 40 lowercase hexadecimal"):
        p.CandidateManifestEntryV1(
            path="src/lib.rs",
            blob_oid="a" * length,
            content_sha256=CONTENT,
        )


def _assert_trusted_anchor_blob_oid_length_refused(length: int) -> None:
    with pytest.raises(ValidationError, match="exactly 40 lowercase hexadecimal"):
        p.TrustedEvaluatorAnchorV1(
            name="local_ci_receipt_verifier",
            path="anomalon/omega_engine/operations/entrypoints/local_ci_receipt_verifier.py",
            blob_oid="a" * length,
            content_sha256=CONTENT,
        )


def test_candidate_manifest_entry_refuses_39_hex_git_oid() -> None:
    _assert_candidate_manifest_blob_oid_length_refused(39)


def test_candidate_manifest_entry_refuses_41_hex_git_oid() -> None:
    _assert_candidate_manifest_blob_oid_length_refused(41)


def test_candidate_manifest_entry_refuses_63_hex_git_oid() -> None:
    _assert_candidate_manifest_blob_oid_length_refused(63)


def test_candidate_manifest_entry_refuses_65_hex_git_oid() -> None:
    _assert_candidate_manifest_blob_oid_length_refused(65)


def test_trusted_evaluator_anchor_refuses_39_hex_git_oid() -> None:
    _assert_trusted_anchor_blob_oid_length_refused(39)


def test_trusted_evaluator_anchor_refuses_41_hex_git_oid() -> None:
    _assert_trusted_anchor_blob_oid_length_refused(41)


def test_trusted_evaluator_anchor_refuses_63_hex_git_oid() -> None:
    _assert_trusted_anchor_blob_oid_length_refused(63)


def test_trusted_evaluator_anchor_refuses_65_hex_git_oid() -> None:
    _assert_trusted_anchor_blob_oid_length_refused(65)


def test_exact_required_pass_set_is_strict_complete() -> None:
    manifest = _manifest("src/lib.rs")
    evaluation = gate_resolution.evaluate_gate_results(
        _results(manifest), candidate_manifest=manifest
    )
    assert evaluation.verdict is p.LocalCiVerdict.PREFLIGHT_PASS
    assert not evaluation.advisory_findings
    assert len(evaluation.quarantine_residuals) == 18


@pytest.mark.parametrize(
    "status",
    (
        p.GateStatus.FAIL,
        p.GateStatus.SKIP,
        p.GateStatus.TIMEOUT,
        p.GateStatus.UNAVAILABLE,
        p.GateStatus.BYPASS,
    ),
)
def test_each_required_nonpass_status_refuses(status: Any) -> None:
    manifest = _manifest("src/lib.rs")
    results = _results(
        manifest,
        statuses={"rustfmt_changed_candidate_v1": status},
    )
    expected = (
        p.LocalCiReceiptErrorCode.SKIP_OR_BYPASS_REFUSED
        if status in {p.GateStatus.SKIP, p.GateStatus.BYPASS}
        else p.LocalCiReceiptErrorCode.REQUIRED_GATE_NONPASS
    )
    _assert_error(
        expected,
        lambda: gate_resolution.evaluate_gate_results(results, candidate_manifest=manifest),
    )


def test_empty_results_refused() -> None:
    manifest = _manifest("src/lib.rs")
    _assert_error(
        p.LocalCiReceiptErrorCode.EMPTY_RESULTS,
        lambda: gate_resolution.evaluate_gate_results((), candidate_manifest=manifest),
    )


def test_duplicate_result_refused() -> None:
    manifest = _manifest("src/lib.rs")
    results = _results(manifest)
    duplicated = (results[0], results[0], *results[2:])
    _assert_error(
        p.LocalCiReceiptErrorCode.DUPLICATE_RESULT,
        lambda: gate_resolution.evaluate_gate_results(duplicated, candidate_manifest=manifest),
    )


def test_unknown_result_refused() -> None:
    manifest = _manifest("src/lib.rs")
    results = list(_results(manifest))
    resolution = gate_resolution.resolve_gate_invocation(p.active_gate_specs()[0], manifest)
    unknown_digest = serialization._resolved_invocation_digest(
        "unknown_gate_v1", resolution.resolved_argv, resolution.resolved_inputs
    )
    results[0] = results[0].model_copy(
        update={
            "gate_id": "unknown_gate_v1",
            "resolved_invocation_sha256": unknown_digest,
        }
    )
    _assert_error(
        p.LocalCiReceiptErrorCode.UNKNOWN_RESULT,
        lambda: gate_resolution.evaluate_gate_results(results, candidate_manifest=manifest),
    )


def test_missing_required_result_refused() -> None:
    manifest = _manifest("src/lib.rs")
    results = _results(manifest)[1:]
    _assert_error(
        p.LocalCiReceiptErrorCode.MISSING_RESULT,
        lambda: gate_resolution.evaluate_gate_results(results, candidate_manifest=manifest),
    )


def test_malformed_result_refused() -> None:
    manifest = _manifest("src/lib.rs")
    results = list(_results(manifest))
    results[0] = p.GateResult.model_construct(**{**results[0].__dict__, "status": "NO"})
    _assert_error(
        p.LocalCiReceiptErrorCode.MALFORMED_RESULT,
        lambda: gate_resolution.evaluate_gate_results(results, candidate_manifest=manifest),
    )


def test_receipt_refuses_wrong_head() -> None:
    receipt = _receipt()
    _assert_error(
        p.LocalCiReceiptErrorCode.RECEIPT_BINDING_MISMATCH,
        lambda: _verify(receipt, expected_head="8" * 40),
    )


def test_receipt_refuses_wrong_expected_main() -> None:
    receipt = _receipt()
    _assert_error(
        p.LocalCiReceiptErrorCode.RECEIPT_BINDING_MISMATCH,
        lambda: _verify(receipt, expected_main="8" * 40),
    )


def test_receipt_refuses_wrong_nonce() -> None:
    receipt = _receipt()
    _assert_error(
        p.LocalCiReceiptErrorCode.RECEIPT_BINDING_MISMATCH,
        lambda: _verify(receipt, nonce="8" * 64),
    )


def test_receipt_refuses_wrong_catalog_digest() -> None:
    receipt = _receipt().model_copy(update={"gate_catalog_sha256": "8" * 64})
    _assert_error(
        p.LocalCiReceiptErrorCode.RECEIPT_BINDING_MISMATCH, lambda: _verify(receipt)
    )


def test_receipt_refuses_anchor_substitution() -> None:
    receipt = _receipt()
    inputs = _verification_inputs(
        receipt.candidate_manifest, anchors=_anchors(content_sha256="8" * 64)
    )
    _assert_error(
        p.LocalCiReceiptErrorCode.RECEIPT_BINDING_MISMATCH,
        lambda: _verify(receipt, verification_inputs=inputs),
    )


def test_load_receipt_refuses_malformed_json(tmp_path: Path) -> None:
    path = tmp_path / "receipt.json"
    path.write_bytes(b'{"schema":')
    _assert_error(
        p.LocalCiReceiptErrorCode.INVALID_JSON,
        lambda: storage.load_local_ci_receipt(path),
    )


def test_load_receipt_refuses_top_level_extra_field(tmp_path: Path) -> None:
    value = _receipt().model_dump(mode="json", by_alias=True)
    value["unexpected"] = False
    path = tmp_path / "receipt.json"
    path.write_bytes(
        json.dumps(value, sort_keys=True, separators=(",", ":")).encode() + b"\n"
    )
    _assert_error(
        p.LocalCiReceiptErrorCode.INVALID_RECORD,
        lambda: storage.load_local_ci_receipt(path),
    )


def test_atomic_write_failure_propagates_and_preserves_prior_bytes(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    target = tmp_path / "receipt.json"
    prior = b"prior exact bytes\n"
    target.write_bytes(prior)

    def refuse_replace(source: Any, destination: Any) -> None:
        del source, destination
        raise OSError("injected replace refusal")

    monkeypatch.setattr(storage.os, "replace", refuse_replace)
    _assert_error(
        p.LocalCiReceiptErrorCode.IO_ERROR,
        lambda: storage.write_local_ci_receipt_atomic(target, _receipt()),
    )
    assert target.read_bytes() == prior
    assert tuple(tmp_path.iterdir()) == (target,)


def test_receipt_authority_is_null_and_execution_authority_false() -> None:
    receipt = _receipt()
    value = receipt.model_dump(mode="json", by_alias=True)
    assert value["authority_effect"] is None
    assert value["creates_execution_authority"] is False
    with pytest.raises(ValidationError):
        p.LocalCiExecutionReceiptV3.model_validate(
            {**value, "creates_execution_authority": True}
        )


def test_quarantined_gate_never_executes() -> None:
    gate = p.quarantined_gate_specs()[0]
    _assert_error(
        p.LocalCiReceiptErrorCode.QUARANTINED_ROUTE,
        lambda: gate_resolution.resolve_gate_invocation(gate, _manifest("src/lib.rs")),
    )


def test_quarantined_gate_cannot_contribute_pass() -> None:
    manifest = _manifest("src/lib.rs")
    gate = p.quarantined_gate_specs()[0]
    argv = ("quarantined",)
    inputs: tuple[str, ...] = ()
    result = p.GateResult(
        gate_id=gate.gate_id,
        status=p.GateStatus.PASS,
        resolved_argv=argv,
        resolved_inputs=inputs,
        resolved_invocation_sha256=serialization._resolved_invocation_digest(
            gate.gate_id, argv, inputs
        ),
        exit_code=0,
        duration_ms=0,
        detail="must refuse",
    )
    _assert_error(
        p.LocalCiReceiptErrorCode.QUARANTINED_GATE_EXECUTED,
        lambda: gate_resolution.evaluate_gate_results((result,), candidate_manifest=manifest),
    )


def test_quarantined_result_refuses_receipt() -> None:
    manifest = _manifest("src/lib.rs")
    gate = p.quarantined_gate_specs()[0]
    argv = ("quarantined",)
    result = p.GateResult(
        gate_id=gate.gate_id,
        status=p.GateStatus.FAIL,
        resolved_argv=argv,
        resolved_inputs=(),
        resolved_invocation_sha256=serialization._resolved_invocation_digest(
            gate.gate_id, argv, ()
        ),
        exit_code=1,
        duration_ms=0,
        detail="must refuse",
    )
    results = (*_results(manifest), result)
    _assert_error(
        p.LocalCiReceiptErrorCode.QUARANTINED_GATE_EXECUTED,
        lambda: gate_resolution.build_local_ci_receipt(
            _invocation(manifest),
            observed_head_after=HEAD,
            observed_main_after=BASE,
            results=results,
        ),
    )


def test_zero_rust_candidate_records_required_pass() -> None:
    manifest = _manifest("README.md")
    result = _results(manifest)[0]
    assert result.status is p.GateStatus.PASS
    assert result.resolved_inputs == ()
    assert result.resolved_argv == ("rustfmt", "--check", "--edition", "2021")


def test_missing_rustfmt_refuses_required_gate() -> None:
    manifest = _manifest("src/lib.rs")
    results = _results(
        manifest,
        statuses={"rustfmt_changed_candidate_v1": p.GateStatus.UNAVAILABLE},
    )
    _assert_error(
        p.LocalCiReceiptErrorCode.REQUIRED_GATE_NONPASS,
        lambda: gate_resolution.evaluate_gate_results(results, candidate_manifest=manifest),
    )


def test_gate_catalog_digest_is_identical_across_two_candidate_manifests() -> None:
    first = _manifest("a.rs")
    second = _manifest("b.rs", "c.py")
    digest = serialization.canonical_gate_catalog_sha256()
    assert digest == serialization.canonical_gate_catalog_sha256()
    assert (
        gate_resolution.resolve_gate_invocation(p.active_gate_specs()[0], first).resolved_argv
        != gate_resolution.resolve_gate_invocation(p.active_gate_specs()[0], second).resolved_argv
    )


def test_candidate_rust_paths_resolve_in_canonical_manifest_order() -> None:
    manifest = _manifest("b.rs", "a.rs", "z.py")
    resolved = gate_resolution.resolve_gate_invocation(p.active_gate_specs()[0], manifest)
    assert resolved.resolved_inputs == ("a.rs", "b.rs")
    assert resolved.resolved_argv[-2:] == ("a.rs", "b.rs")


def test_staged_and_worktree_paths_cannot_extend_resolved_rustfmt_argv() -> None:
    manifest = _manifest("manifest.rs")
    staged_paths = ("staged.rs",)
    worktree_paths = ("worktree.rs",)
    del staged_paths, worktree_paths
    signature = inspect.signature(gate_resolution.resolve_gate_invocation)
    assert tuple(signature.parameters) == (
        "gate",
        "candidate_manifest",
        "serializer",
    )
    resolved = gate_resolution.resolve_gate_invocation(p.active_gate_specs()[0], manifest)
    assert resolved.resolved_inputs == ("manifest.rs",)


def test_gate_result_binds_exact_resolved_input_tuple_and_digest() -> None:
    manifest = _manifest("a.rs", "b.py")
    result = _results(manifest)[0]
    changed_inputs = ("other.rs",)
    changed_argv = (*result.resolved_argv[:-1], *changed_inputs)
    changed = result.model_copy(
        update={
            "resolved_argv": changed_argv,
            "resolved_inputs": changed_inputs,
            "resolved_invocation_sha256": serialization._resolved_invocation_digest(
                result.gate_id, changed_argv, changed_inputs
            ),
        }
    )
    results = (changed, *_results(manifest)[1:])
    _assert_error(
        p.LocalCiReceiptErrorCode.RESULT_BINDING_MISMATCH,
        lambda: gate_resolution.evaluate_gate_results(results, candidate_manifest=manifest),
    )


def test_advisory_nonpass_yields_preflight_pass_with_advisory_findings() -> None:
    manifest = _manifest("src/lib.rs")
    gate_id = "gate_truth_schema_v1"
    results = _results(manifest, statuses={gate_id: p.GateStatus.FAIL})
    evaluation = gate_resolution.evaluate_gate_results(results, candidate_manifest=manifest)
    assert evaluation.verdict is p.LocalCiVerdict.PREFLIGHT_PASS_WITH_ADVISORY_FINDINGS
    assert [(item.gate_id, item.status) for item in evaluation.advisory_findings] == [
        (gate_id, "FAIL")
    ]


def test_advisory_skip_refuses() -> None:
    manifest = _manifest("src/lib.rs")
    results = _results(
        manifest,
        statuses={"gate_truth_schema_v1": p.GateStatus.SKIP},
    )
    _assert_error(
        p.LocalCiReceiptErrorCode.SKIP_OR_BYPASS_REFUSED,
        lambda: gate_resolution.evaluate_gate_results(results, candidate_manifest=manifest),
    )


def test_missing_advisory_result_refuses() -> None:
    manifest = _manifest("src/lib.rs")
    results = _results(manifest)[:-1]
    _assert_error(
        p.LocalCiReceiptErrorCode.MISSING_RESULT,
        lambda: gate_resolution.evaluate_gate_results(results, candidate_manifest=manifest),
    )


def test_required_and_advisory_results_are_exactly_once_and_in_catalog_order() -> None:
    manifest = _manifest("src/lib.rs")
    results = list(_results(manifest))
    results[2], results[3] = results[3], results[2]
    _assert_error(
        p.LocalCiReceiptErrorCode.RESULT_ORDER_MISMATCH,
        lambda: gate_resolution.evaluate_gate_results(results, candidate_manifest=manifest),
    )


def test_receipt_refuses_quarantine_residual_substitution() -> None:
    receipt = _receipt()
    residuals = list(receipt.quarantine_residuals)
    residuals[0] = residuals[0].model_copy(update={"reason": "substituted"})
    changed = receipt.model_copy(update={"quarantine_residuals": tuple(residuals)})
    _assert_error(
        p.LocalCiReceiptErrorCode.RECEIPT_DERIVATION_MISMATCH,
        lambda: _verify(changed),
    )


def test_receipt_refuses_advisory_finding_substitution() -> None:
    receipt = _receipt(statuses={"gate_truth_schema_v1": p.GateStatus.FAIL})
    findings = list(receipt.advisory_findings)
    findings[0] = findings[0].model_copy(update={"detail": "substituted"})
    changed = receipt.model_copy(update={"advisory_findings": tuple(findings)})
    _assert_error(
        p.LocalCiReceiptErrorCode.RECEIPT_DERIVATION_MISMATCH,
        lambda: _verify(changed),
    )


def test_receipt_refuses_wrong_observed_main_before() -> None:
    receipt = _receipt()
    inputs = _verification_inputs(
        receipt.candidate_manifest, observed_main_before="8" * 40
    )
    _assert_error(
        p.LocalCiReceiptErrorCode.RECEIPT_BINDING_MISMATCH,
        lambda: _verify(receipt, verification_inputs=inputs),
    )


def test_receipt_refuses_wrong_observed_main_after() -> None:
    receipt = _receipt()
    inputs = _verification_inputs(
        receipt.candidate_manifest, observed_main_after="8" * 40
    )
    _assert_error(
        p.LocalCiReceiptErrorCode.RECEIPT_BINDING_MISMATCH,
        lambda: _verify(receipt, verification_inputs=inputs),
    )


def test_quarantined_catalog_entries_have_no_pass_or_execution_surface() -> None:
    assert all(
        gate.timeout_seconds == 0
        and gate.route.runner_kind == "QUARANTINED"
        and not hasattr(gate.route, "argv")
        and not hasattr(gate.route, "argv_prefix")
        for gate in p.quarantined_gate_specs()
    )


def test_production_gate_runner_never_spawns_py() -> None:
    manifest = _manifest("src/lib.rs")
    python_specs = tuple(
        gate for gate in p.active_gate_specs() if gate.route.runner_kind == "PYTHON"
    )
    assert python_specs
    for gate in python_specs:
        resolved = gate_resolution.resolve_gate_invocation(gate, manifest)
        assert resolved.resolved_argv[:2] == (sys.executable, "-B")
        assert resolved.resolved_argv[0].casefold() != "py"


def test_catalog_is_the_only_route_map() -> None:
    source = _SOURCE.read_text(encoding="utf-8")
    assert "PRIVATE_ROUTE" not in source
    assert len(p.active_gate_specs()) == 19
    assert len(p.quarantined_gate_specs()) == 18


def test_canonical_receipt_round_trip_is_exact(tmp_path: Path) -> None:
    receipt = _receipt()
    target = tmp_path / "receipt.json"
    storage.write_local_ci_receipt_atomic(target, receipt)
    assert target.read_bytes() == serialization.canonical_local_ci_json_bytes(receipt)
    assert storage.load_local_ci_receipt(target) == receipt


def test_receipt_parser_refuses_duplicate_keys() -> None:
    canonical = serialization.canonical_local_ci_json_bytes(_receipt())
    duplicate = canonical.replace(
        b'{"authority_effect":null,',
        b'{"authority_effect":null,"authority_effect":null,',
        1,
    )
    _assert_error(
        p.LocalCiReceiptErrorCode.DUPLICATE_KEY,
        lambda: serialization.parse_local_ci_receipt(duplicate),
    )


def test_receipt_parser_refuses_noncanonical_whitespace() -> None:
    canonical = serialization.canonical_local_ci_json_bytes(_receipt())
    noncanonical = canonical.replace(b":null", b": null", 1)
    _assert_error(
        p.LocalCiReceiptErrorCode.NON_CANONICAL_BYTES,
        lambda: serialization.parse_local_ci_receipt(noncanonical),
    )


def test_receipt_refuses_candidate_manifest_substitution() -> None:
    receipt = _receipt()
    substituted = _manifest("different.rs")
    inputs = _verification_inputs(substituted)
    _assert_error(
        p.LocalCiReceiptErrorCode.RECEIPT_BINDING_MISMATCH,
        lambda: _verify(receipt, verification_inputs=inputs),
    )


@pytest.mark.parametrize("field", ("observed_head_before", "observed_head_after"))
def test_receipt_refuses_wrong_observed_head(field: str) -> None:
    receipt = _receipt()
    inputs = _verification_inputs(receipt.candidate_manifest, **{field: "8" * 40})
    _assert_error(
        p.LocalCiReceiptErrorCode.RECEIPT_BINDING_MISMATCH,
        lambda: _verify(receipt, verification_inputs=inputs),
    )


def test_manifest_rehydration_accepts_safe_base_and_refuses_evil_nested_subclass() -> (
    None
):
    safe = _manifest("src/lib.rs")
    assert serialization.canonical_candidate_manifest_sha256(safe)

    class EvilEntry(p.CandidateManifestEntryV1):
        escape_path: str

    evil_entry = EvilEntry(
        path="src/lib.rs",
        blob_oid=BLOB,
        content_sha256=CONTENT,
        escape_path="../outside",
    )
    evil = safe.model_copy(update={"entries": (evil_entry,)})
    _assert_error(
        p.LocalCiReceiptErrorCode.INVALID_RECORD,
        lambda: serialization.canonical_candidate_manifest_sha256(evil),
    )


def test_manifest_model_copy_parent_escape_refuses_hash_and_resolution() -> None:
    safe = _manifest("src/lib.rs")
    escaped_entry = safe.entries[0].model_copy(update={"path": "../outside.rs"})
    escaped = safe.model_copy(update={"entries": (escaped_entry,)})
    for operation in (
        lambda: serialization.canonical_candidate_manifest_sha256(escaped),
        lambda: gate_resolution.resolve_gate_invocation(p.active_gate_specs()[0], escaped),
    ):
        _assert_error(p.LocalCiReceiptErrorCode.INVALID_RECORD, operation)


def test_gate_spec_rehydration_refuses_subclass_and_model_copy_route_escape() -> None:
    gate = p.active_gate_specs()[1]

    class EvilPythonRoute(p.PythonGateRouteV1):
        bypass: bool

    evil_route = EvilPythonRoute(
        entrypoint=gate.route.entrypoint,
        argv=gate.route.argv,
        bypass=True,
    )
    evil_gate = gate.model_copy(update={"route": evil_route})
    _assert_error(
        p.LocalCiReceiptErrorCode.INVALID_RECORD,
        lambda: gate_resolution.resolve_gate_invocation(evil_gate, _manifest("src/lib.rs")),
    )

    escaped_route = gate.route.model_copy(update={"entrypoint": "../outside.py"})
    escaped_gate = gate.model_copy(update={"route": escaped_route})
    _assert_error(
        p.LocalCiReceiptErrorCode.INVALID_RECORD,
        lambda: gate_resolution.resolve_gate_invocation(escaped_gate, _manifest("src/lib.rs")),
    )


def test_invocation_rehydration_refuses_evil_and_escaped_anchor() -> None:
    invocation = _invocation()
    anchor = invocation.evaluator_anchors[0]

    class EvilAnchor(p.EvaluatorAnchorV1):
        authority_claim: str

    evil_anchor = EvilAnchor(**anchor.model_dump(), authority_claim="execute")
    escaped_anchor = anchor.model_copy(update={"path": "../outside.py"})
    for candidate_anchor in (evil_anchor, escaped_anchor):
        changed = invocation.model_copy(
            update={"evaluator_anchors": (candidate_anchor,)}
        )
        _assert_error(
            p.LocalCiReceiptErrorCode.INVALID_RECORD,
            lambda changed=changed: gate_resolution.build_local_ci_receipt(
                changed,
                observed_head_after=HEAD,
                observed_main_after=BASE,
                results=_results(invocation.candidate_manifest),
            ),
        )


def test_result_rehydration_refuses_evil_subclass_and_model_copy_gate_escape() -> None:
    manifest = _manifest("src/lib.rs")
    results = list(_results(manifest))
    base = results[0]

    class EvilResult(p.GateResult):
        bypass: bool

    evil = EvilResult(**base.model_dump(), bypass=True)
    escaped = base.model_copy(update={"gate_id": "../outside"})
    for changed_result in (evil, escaped):
        changed = (changed_result, *results[1:])
        _assert_error(
            p.LocalCiReceiptErrorCode.MALFORMED_RESULT,
            lambda changed=changed: gate_resolution.evaluate_gate_results(
                changed, candidate_manifest=manifest
            ),
        )


@pytest.mark.parametrize("field,value", (("duration_ms", 2), ("detail", "changed")))
def test_pass_measurement_substitution_refuses_unchanged_external_results_digest(
    field: str, value: Any
) -> None:
    receipt = _receipt()
    results = list(receipt.results)
    results[0] = results[0].model_copy(update={field: value})
    changed = receipt.model_copy(update={"results": tuple(results)})
    _assert_error(
        p.LocalCiReceiptErrorCode.RECEIPT_DERIVATION_MISMATCH,
        lambda: _verify(changed),
    )


def test_receipt_refuses_results_sha256_substitution() -> None:
    receipt = _receipt()
    results = list(receipt.results)
    results[0] = results[0].model_copy(update={"detail": "changed"})
    changed_results = tuple(results)
    changed = receipt.model_copy(
        update={
            "results": changed_results,
            "results_sha256": serialization.canonical_gate_results_sha256(changed_results),
        }
    )
    _assert_error(
        p.LocalCiReceiptErrorCode.RECEIPT_BINDING_MISMATCH,
        lambda: _verify(
            changed,
            verification_inputs=_verification_inputs(
                changed.candidate_manifest,
                expected_results_sha256=receipt.results_sha256,
            ),
        ),
    )


def test_receipt_verification_requires_external_expected_results_sha256() -> None:
    receipt = _receipt()
    with pytest.raises(TypeError):
        receipt_verifier.verify_local_ci_receipt(
            receipt,
            expected_head=HEAD,
            expected_main=BASE,
            nonce=NONCE,
        )


def test_receipt_cannot_self_supply_expected_results_sha256() -> None:
    receipt = _receipt()
    _assert_error(
        p.LocalCiReceiptErrorCode.INVALID_RECORD,
        lambda: receipt_verifier.verify_local_ci_receipt(
            receipt,
            expected_head=HEAD,
            expected_main=BASE,
            nonce=NONCE,
            verification_inputs=receipt,
        ),
    )


@pytest.mark.parametrize(
    "status,exit_code",
    (
        (p.GateStatus.PASS, 1),
        (p.GateStatus.FAIL, 0),
        (p.GateStatus.TIMEOUT, 1),
        (p.GateStatus.UNAVAILABLE, 1),
        (p.GateStatus.SKIP, 1),
        (p.GateStatus.BYPASS, 1),
    ),
)
def test_gate_result_refuses_incoherent_status_and_exit_code(
    status: Any, exit_code: int
) -> None:
    gate = p.active_gate_specs()[0]
    manifest = _manifest("src/lib.rs")
    resolved = gate_resolution.resolve_gate_invocation(gate, manifest)
    with pytest.raises(ValidationError):
        p.GateResult(
            gate_id=gate.gate_id,
            status=status,
            resolved_argv=resolved.resolved_argv,
            resolved_inputs=resolved.resolved_inputs,
            resolved_invocation_sha256=resolved.resolved_invocation_sha256,
            exit_code=exit_code,
            duration_ms=1,
            detail="incoherent",
        )


def test_gate_result_refuses_bool_and_timeout_exceeding_duration() -> None:
    gate = p.active_gate_specs()[0]
    manifest = _manifest("src/lib.rs")
    resolved = gate_resolution.resolve_gate_invocation(gate, manifest)
    with pytest.raises(ValidationError):
        p.GateResult(
            gate_id=gate.gate_id,
            status=p.GateStatus.PASS,
            resolved_argv=resolved.resolved_argv,
            resolved_inputs=resolved.resolved_inputs,
            resolved_invocation_sha256=resolved.resolved_invocation_sha256,
            exit_code=0,
            duration_ms=True,
            detail="boolean duration",
        )
    results = list(_results(manifest))
    results[0] = results[0].model_copy(
        update={"duration_ms": gate.timeout_seconds * 1_000 + 1_001}
    )
    _assert_error(
        p.LocalCiReceiptErrorCode.DURATION_OUT_OF_BOUNDS,
        lambda: gate_resolution.evaluate_gate_results(results, candidate_manifest=manifest),
    )


def test_gate_result_refuses_unbounded_detail() -> None:
    gate = p.active_gate_specs()[0]
    manifest = _manifest("src/lib.rs")
    with pytest.raises(ValidationError):
        gate_resolution.build_gate_result(
            gate,
            manifest,
            status=p.GateStatus.PASS,
            exit_code=0,
            duration_ms=1,
            detail="x" * (p._MAX_DETAIL_CHARACTERS + 1),
        )


def test_parser_refuses_bytes_subclass_before_decode_override() -> None:
    class DecodeBomb(bytes):
        def decode(self, *args: Any, **kwargs: Any) -> str:
            del args, kwargs
            raise RuntimeError("decode override executed")

    bomb = DecodeBomb(serialization.canonical_local_ci_json_bytes(_receipt()))
    _assert_error(
        p.LocalCiReceiptErrorCode.BYTES_REQUIRED,
        lambda: serialization.parse_local_ci_receipt(bomb),
    )


def test_parser_refuses_5000_digit_integer_with_typed_error() -> None:
    payload = (
        b'{"schema":"omega.local_ci.execution_receipt.v3","value":'
        + b"9" * 5_000
        + b"}\n"
    )
    _assert_error(
        p.LocalCiReceiptErrorCode.INTEGER_LEXEME_TOO_LONG,
        lambda: serialization.parse_local_ci_receipt(payload),
    )


def test_atomic_writer_refuses_nul_and_non_path_targets(tmp_path: Path) -> None:
    receipt = _receipt()
    for target in (str(tmp_path / "receipt.json"), Path("bad\0receipt.json")):
        _assert_error(
            p.LocalCiReceiptErrorCode.INVALID_PATH,
            lambda target=target: storage.write_local_ci_receipt_atomic(target, receipt),
        )


def test_atomic_writer_refuses_final_symlink(tmp_path: Path) -> None:
    real = tmp_path / "real.json"
    real.write_bytes(b"prior\n")
    link = tmp_path / "receipt.json"
    link.symlink_to(real)
    _assert_error(
        p.LocalCiReceiptErrorCode.REPARSE_POINT_REFUSED,
        lambda: storage.write_local_ci_receipt_atomic(link, _receipt()),
    )
    assert real.read_bytes() == b"prior\n"
    assert link.is_symlink()


def test_atomic_writer_refuses_symlink_parent(tmp_path: Path) -> None:
    actual = tmp_path / "actual"
    actual.mkdir()
    linked = tmp_path / "linked"
    linked.symlink_to(actual, target_is_directory=True)
    target = linked / "receipt.json"
    _assert_error(
        p.LocalCiReceiptErrorCode.REPARSE_POINT_REFUSED,
        lambda: storage.write_local_ci_receipt_atomic(target, _receipt()),
    )
    assert not (actual / "receipt.json").exists()


def test_atomic_writer_fsync_failure_preserves_prior_bytes_and_cleans_temp(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    target = tmp_path / "receipt.json"
    prior = b"prior exact bytes\n"
    target.write_bytes(prior)

    def refuse_fsync(descriptor: int) -> None:
        del descriptor
        raise OSError("injected fsync refusal")

    monkeypatch.setattr(storage.os, "fsync", refuse_fsync)
    _assert_error(
        p.LocalCiReceiptErrorCode.IO_ERROR,
        lambda: storage.write_local_ci_receipt_atomic(target, _receipt()),
    )
    assert target.read_bytes() == prior
    assert tuple(tmp_path.iterdir()) == (target,)


def test_trusted_verifier_emits_exactly_one_receipt_sha256_after_success(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    receipt = _receipt()
    data = serialization.canonical_local_ci_json_bytes(receipt)
    verification_inputs = _verification_inputs(
        receipt.candidate_manifest,
        expected_results_sha256=receipt.results_sha256,
    )
    monkeypatch.setattr(
        host,
        "observe_local_ci_verification_inputs",
        lambda *_args, **_kwargs: verification_inputs,
    )
    monkeypatch.setattr(
        entrypoint,
        "_bind_trusted_verifier_context",
        lambda **_kwargs: entrypoint.TrustedVerifierContext(
            host,
            receipt.evaluator_anchors,
        ),
    )
    assert (
        entrypoint.main(
            [
                "verify",
                "--trusted-repository",
                str(ROOT),
                "--trusted-head",
                HEAD,
                "--repository",
                str(tmp_path),
                "--receipt-file",
                str(tmp_path / "receipt.json"),
                "--expected-head",
                HEAD,
                "--expected-main",
                BASE,
                "--nonce",
                NONCE,
                "--expected-results-sha256",
                receipt.results_sha256,
            ],
            dependencies=entrypoint.VerifierDependencies(
                receipt_reader=lambda _path: data,
                receipt_parser=serialization.parse_local_ci_receipt_bytes,
                receipt_verifier=receipt_verifier.verify_local_ci_receipt,
            ),
        )
        == 0
    )
    assert capsys.readouterr().out == (
        "OMEGA_LOCAL_CI_RECEIPT_SHA256=" + hashlib.sha256(data).hexdigest() + "\n"
    )


def test_canonical_module_execution_catches_host_refusal_as_typed(
    tmp_path: Path,
) -> None:
    repository = ROOT
    completed = subprocess.run(
        (
            sys.executable,
            "-B",
            "-m",
            "anomalon.omega_engine.operations.entrypoints.local_ci_receipt_verifier",
            "verify",
            "--trusted-repository",
            str(repository),
            "--trusted-head",
            "0" * 40,
            "--repository",
            str(tmp_path),
            "--receipt-file",
            str(tmp_path / "absent.json"),
            "--expected-head",
            HEAD,
            "--expected-main",
            BASE,
            "--nonce",
            NONCE,
            "--expected-results-sha256",
            "8" * 64,
        ),
        cwd=repository,
        check=False,
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert completed.returncode == 2
    assert completed.stdout == ""
    assert "local_ci_receipt_verifier: REFUSED:" in completed.stderr
    assert any(
        refusal in completed.stderr
        for refusal in (
            "repository index/worktree porcelain is not exactly clean",
            "trusted repository HEAD does not equal trusted_head",
            "trusted and candidate repositories must be disjoint",
        )
    )
    assert "Traceback" not in completed.stderr


def test_module_identity_binding_refuses_existing_conflict(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    canonical_name = "anomalon.omega_engine.operations.entrypoints.local_ci_receipt_verifier"
    conflicting = types.ModuleType(canonical_name)
    monkeypatch.setitem(entrypoint.__dict__, "__name__", "__main__")
    main_was_present = "__main__" in sys.modules
    prior_main = sys.modules.get("__main__")
    canonical_was_present = canonical_name in sys.modules
    prior_canonical = sys.modules.get(canonical_name)
    try:
        sys.modules["__main__"] = entrypoint
        sys.modules[canonical_name] = conflicting
        _assert_error(
            p.LocalCiReceiptErrorCode.INVALID_RECORD,
            entrypoint._bind_canonical_module_identity,
        )
    finally:
        if main_was_present:
            sys.modules["__main__"] = prior_main
        else:
            sys.modules.pop("__main__", None)
        if canonical_was_present:
            sys.modules[canonical_name] = prior_canonical
        else:
            sys.modules.pop(canonical_name, None)


def test_protocol_verifier_refuses_trusted_head_move_before_receipt_read(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    read_started = False

    def moved(*_args: object, **_kwargs: object) -> object:
        raise p.LocalCiReceiptError(
            p.LocalCiReceiptErrorCode.INVALID_RECORD,
            "trusted repository HEAD does not equal trusted_head",
        )

    def forbidden_read(_path: Path) -> bytes:
        nonlocal read_started
        read_started = True
        raise AssertionError("receipt read after trusted HEAD move")

    monkeypatch.setattr(host, "derive_trusted_evaluator_baseline", moved)
    assert (
        entrypoint.main(
            [
                "verify",
                "--trusted-repository",
                str(ROOT),
                "--trusted-head",
                HEAD,
                "--repository",
                str(tmp_path),
                "--receipt-file",
                str(tmp_path / "receipt.json"),
                "--expected-head",
                HEAD,
                "--expected-main",
                BASE,
                "--nonce",
                NONCE,
                "--expected-results-sha256",
                "8" * 64,
            ],
            dependencies=entrypoint.VerifierDependencies(
                receipt_reader=forbidden_read,
                receipt_parser=serialization.parse_local_ci_receipt_bytes,
                receipt_verifier=receipt_verifier.verify_local_ci_receipt,
            ),
        )
        == 2
    )
    assert read_started is False


def test_protocol_verifier_refuses_module_locus_drift(tmp_path: Path) -> None:
    trusted = tmp_path / "trusted"
    candidate = tmp_path / "candidate"
    candidate.mkdir()
    (trusted / "anomalon/omega_engine/operations" / "entrypoints").mkdir(parents=True)
    (trusted / "anomalon/omega_engine/operations" / "use_cases" / "cicd").mkdir(
        parents=True
    )
    (trusted / "anomalon/omega_engine/operations" / "use_cases" / "cicd" / "local_ci.py").write_text(
        "# different host locus\n", encoding="utf-8"
    )
    (trusted / "anomalon/omega_engine/operations" / "entrypoints" / "local_ci_receipt_verifier.py").write_text(
        "# different verifier locus\n", encoding="utf-8"
    )
    _assert_error(
        p.LocalCiReceiptErrorCode.INVALID_PATH,
        lambda: entrypoint._bind_trusted_verifier_context(
            trusted_repository=trusted,
            trusted_head=HEAD,
            candidate_repository=candidate,
        ),
    )


def test_verifier_single_buffer_resists_receipt_swap_race(tmp_path: Path) -> None:
    receipt = _receipt()
    original = serialization.canonical_local_ci_json_bytes(receipt)
    path = tmp_path / "receipt.json"
    path.write_bytes(original)
    captured = storage._read_receipt_buffer_once(path)
    path.write_bytes(b"substituted after verifier read\n")
    assert serialization.parse_local_ci_receipt_bytes(captured) == receipt


def test_verifier_accepts_receipt_at_exact_4194304_byte_limit(
    tmp_path: Path,
) -> None:
    path = tmp_path / "receipt.json"
    path.write_bytes(b"x" * p.MAX_RECEIPT_BYTES)
    assert len(storage._read_receipt_buffer_once(path)) == p.MAX_RECEIPT_BYTES


def test_verifier_refuses_receipt_at_4194305_bytes(tmp_path: Path) -> None:
    path = tmp_path / "receipt.json"
    path.write_bytes(b"x" * (p.MAX_RECEIPT_BYTES + 1))
    _assert_error(
        p.LocalCiReceiptErrorCode.INPUT_TOO_LARGE,
        lambda: storage._read_receipt_buffer_once(path),
    )


def test_load_receipt_uses_bounded_one_open_max_plus_one(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    exact = b"x" * p.MAX_RECEIPT_BYTES
    path = tmp_path / "receipt.json"
    path.write_bytes(exact)
    monkeypatch.setattr(storage, "parse_local_ci_receipt", lambda data: data)
    assert storage.load_local_ci_receipt(path) == exact
    path.write_bytes(exact + b"x")
    _assert_error(
        p.LocalCiReceiptErrorCode.INPUT_TOO_LARGE,
        lambda: storage.load_local_ci_receipt(path),
    )


def test_verifier_hash_parse_and_verify_use_the_same_single_buffer(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    receipt = _receipt()
    data = serialization.canonical_local_ci_json_bytes(receipt)
    verification_inputs = _verification_inputs(
        receipt.candidate_manifest,
        expected_results_sha256=receipt.results_sha256,
    )
    parsed: list[bytes] = []
    verified: list[object] = []
    original_parse = serialization.parse_local_ci_receipt_bytes
    original_verify = receipt_verifier.verify_local_ci_receipt

    def parse_once(buffer: bytes) -> Any:
        parsed.append(buffer)
        return original_parse(buffer)

    def verify_same(value: Any, **kwargs: Any) -> Any:
        verified.append(value)
        return original_verify(value, **kwargs)

    monkeypatch.setattr(
        host,
        "observe_local_ci_verification_inputs",
        lambda *_args, **_kwargs: verification_inputs,
    )
    monkeypatch.setattr(
        entrypoint,
        "_bind_trusted_verifier_context",
        lambda **_kwargs: entrypoint.TrustedVerifierContext(
            host,
            receipt.evaluator_anchors,
        ),
    )
    assert (
        entrypoint.main(
            [
                "verify",
                "--trusted-repository",
                str(ROOT),
                "--trusted-head",
                HEAD,
                "--repository",
                str(tmp_path),
                "--receipt-file",
                str(tmp_path / "receipt.json"),
                "--expected-head",
                HEAD,
                "--expected-main",
                BASE,
                "--nonce",
                NONCE,
                "--expected-results-sha256",
                receipt.results_sha256,
            ],
            dependencies=entrypoint.VerifierDependencies(
                receipt_reader=lambda _path: data,
                receipt_parser=parse_once,
                receipt_verifier=verify_same,
            ),
        )
        == 0
    )
    assert parsed == [data]
    assert verified == [receipt]


def test_tautology_catalog_route_executes_and_rejects_new_literal_assertions(
    tmp_path: Path,
) -> None:
    gate = next(g for g in p.active_gate_specs() if g.gate_id == "rust_tautology_ratchet_v1")
    invocation = gate_resolution.resolve_gate_invocation(gate, _manifest("src/lib.rs"))
    fixture = tmp_path / "candidate.rs"
    fixture.write_text("fn identity(x: usize) -> usize { x }\n", encoding="utf-8")
    command = [*invocation.resolved_argv[:-1], str(fixture)]
    passed = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
    assert passed.returncode == 0, passed.stdout + passed.stderr
    fixture.write_text("#[test] fn fabricated_check() { assert!(true); }\n", encoding="utf-8")
    refused = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
    assert refused.returncode == 1, refused.stdout + refused.stderr
    assert "ASSERT_LITERAL" in refused.stdout + refused.stderr
