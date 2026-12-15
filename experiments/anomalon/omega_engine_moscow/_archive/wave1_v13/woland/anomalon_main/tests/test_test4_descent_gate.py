"""Test 4 (H_transfer) compares Rust and Python commitment bytes on frozen descent inputs.

It exercises Hella and WolandBoutController through the native gate, checks the
60 held-out cases for zero false positives and false negatives, and runs an
obstruction-to-repair cycle.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import os
from dataclasses import replace
from pathlib import Path

import pytest

import omega_engine_woland  # noqa: F401  (registers DefaultNativeOperationPort)
from omega_engine_operations.domain.rop.result import Ok
from omega_engine_woland.controllers.woland_bout_controller import WolandBoutController
from omega_engine_woland.domain.debate.hella import (
    ABSTENTION_RECEIPT_TAG,
    FACTOR_WITNESS_TAG,
    PINNED_DERIVATION_DAG_SHA256,
    REPAIR_PROGRESS_TAG,
    HellaDebateRole,
    canonical_jcs_bytes,
    compute_request_sha256,
    domain_separated_envelope_sha256,
    is_canonical_nonneg_decimal,
    parse_allowed_channels_policy,
    parse_strict_jcs_bytes,
    verify_gate_decision_envelope,
    verify_gate_decision_matches_request,
    verify_repair_progress_envelope,
    verify_repair_progress_matches_request,
)
from omega_engine_woland.domain.native import get_native_support_port, invoke as invoke_native

WORKTREE_ROOT = Path(__file__).resolve().parents[2]
FIXTURES_DIR = (
    WORKTREE_ROOT
    / "omega_engine"
    / "crates_rs"
    / "tests"
    / "omega_woland"
    / "fixtures"
    / "test4_descent_benchmark"
)


@pytest.fixture(autouse=True)
def pin_worktree_host_binary(monkeypatch):
    """Ensure Python invokes this worktree's freshly built `omega_symbol_game` binary."""
    target = WORKTREE_ROOT / "omega_engine" / "crates_rs" / "target"
    exe = "omega_symbol_game.exe" if os.name == "nt" else "omega_symbol_game"
    for profile in ("debug", "release"):
        candidate = target / profile / exe
        if candidate.is_file():
            monkeypatch.setenv("OMEGA_SYMBOL_GAME_HOST", str(candidate))
            return
    pytest.fail(
        f"Worktree native host binary not found under {target}; "
        "build with `cargo build -p omega_symbol_game`"
    )


def test_rust_and_python_jcs_byte_identity_on_frozen_vectors():
    vectors = json.loads((FIXTURES_DIR / "jcs_frozen_vectors.json").read_text(encoding="utf-8"))
    port = get_native_support_port()

    # Each implementation must match the frozen UTF-8 bytes and domain-separated digest.
    seen_digests: dict[str, str] = {}
    for vec in vectors["valid_vectors"]:
        vid = vec["id"]
        tag = vec["tag"]
        raw_text = vec["raw_json"]
        raw_bytes = raw_text.encode("utf-8")

        py_parsed = parse_strict_jcs_bytes(raw_bytes)
        py_canonical = canonical_jcs_bytes(py_parsed)
        py_digest = domain_separated_envelope_sha256(tag, py_parsed)

        rust_reply = invoke_native(
            port,
            "descent_gate_jcs_canonicalize",
            tag=tag,
            body_json=raw_text,
        )
        assert isinstance(rust_reply, Ok), f"{vid}: Rust refused the valid commitment input: {rust_reply}"
        rust_out = rust_reply.value

        assert py_canonical == vec["expected_canonical_jcs"].encode("utf-8"), vid
        assert rust_out["canonical_jcs"].encode("utf-8") == py_canonical, vid
        assert py_digest == vec["expected_envelope_sha256"], vid
        assert rust_out["envelope_sha256"] == py_digest, vid
        assert rust_out["authority_effect"] == "None", vid
        seen_digests[vid] = py_digest

    # 9007199254740992 vs 9007199254740993 must never collapse in either language
    assert (
        seen_digests["V1_int64_9007199254740992_reordered"]
        != seen_digests["V2_int64_9007199254740993_distinct"]
    )
    assert is_canonical_nonneg_decimal("0")
    assert is_canonical_nonneg_decimal("9007199254740993")
    assert not is_canonical_nonneg_decimal("01")
    assert not is_canonical_nonneg_decimal("-0")

    # Both implementations must return the refusal code recorded for each invalid input.
    for vec in vectors["invalid_vectors"]:
        vid = vec["id"]
        raw_text = vec["raw_json"]
        expected_code = vec["expected_error_code"]
        tag = vec.get("tag", FACTOR_WITNESS_TAG)

        with pytest.raises(ValueError, match=expected_code):
            parsed = parse_strict_jcs_bytes(raw_text.encode("utf-8"))
            domain_separated_envelope_sha256(tag, parsed)

        rust_reply = invoke_native(
            port,
            "descent_gate_jcs_canonicalize",
            tag=tag,
            body_json=raw_text,
        )
        assert not isinstance(rust_reply, Ok), f"{vid}: Rust accepted an input that the frozen vector marks invalid"
        assert rust_reply.error.code == expected_code, f"{vid}: {rust_reply.error}"

    # Malformed JSON must produce the same syntax refusal in both implementations.
    for bad_syntax in ('{"a":"1",}', '{"a":}', '["a","b"'):
        with pytest.raises(ValueError, match="JCS_SYNTAX_ERROR"):
            parse_strict_jcs_bytes(bad_syntax.encode("utf-8"))
        rust_reply = invoke_native(
            port,
            "descent_gate_jcs_canonicalize",
            tag=FACTOR_WITNESS_TAG,
            body_json=bad_syntax,
        )
        assert not isinstance(rust_reply, Ok)
        assert rust_reply.error.code == "JCS_SYNTAX_ERROR", (bad_syntax, rust_reply.error)


def test_hella_consumes_authoritative_rust_gate_across_all_60_frozen_benchmark_cases(tmp_path):
    manifest_bytes = (FIXTURES_DIR / "benchmark_inputs.json").read_bytes()
    expected_sha = (FIXTURES_DIR / "benchmark_manifest_sha256.txt").read_text(encoding="utf-8").strip()
    assert hashlib.sha256(manifest_bytes).hexdigest() == expected_sha

    inputs_doc = json.loads(manifest_bytes.decode("utf-8"))
    labels_doc = json.loads(
        (FIXTURES_DIR / "benchmark_expected_labels.json").read_text(encoding="utf-8")
    )
    assert labels_doc["manifest_sha256"] == expected_sha

    cases = inputs_doc["cases"]
    labels = labels_doc["labels"]
    assert len(cases) == 60

    hella = HellaDebateRole()
    tp = tn = fp = fn = 0
    conjunction_seen = 0
    stage_b_residue_seen = 0
    stage_b_parity_seen = 0

    for case, label in zip(cases, labels, strict=True):
        cid = case["case_id"]
        case_dir = tmp_path / cid
        case_dir.mkdir(parents=True, exist_ok=True)
        for rel_path, content in case["request"]["receipt_files"].items():
            full = case_dir / rel_path
            full.parent.mkdir(parents=True, exist_ok=True)
            full.write_bytes(content.encode("utf-8"))

        objection, decision = hella.screen_summary_collapse(
            cid,
            case["request"],
            receipt_root=case_dir,
        )
        assert objection.authority_effect == "None"
        assert verify_gate_decision_envelope(decision), f"{cid}: invalid envelope"

        expected_pos = label["expected_outcome_bit"] == "1"
        actual_pos = (decision["decision"] == "Admitted") and (not objection.blocking)
        assert decision["summary_collapse_blocked"] is (not actual_pos)

        if expected_pos and actual_pos:
            tp += 1
        elif (not expected_pos) and (not actual_pos):
            tn += 1
        elif (not expected_pos) and actual_pos:
            fp += 1
        else:
            fn += 1

        if actual_pos:
            cert = decision["certificate"]
            assert f"PositiveCertificate::{cert['certificate_kind']}" == label["expected_reason_variant"]
            expected_cert = label["expected_certificate"]
            if cert["certificate_kind"] == "ReportFactor":
                assert cert["rows"] == expected_cert["rows"], cid
                assert cert["inventory_len"] == expected_cert["inventory_len"], cid
            elif cert["certificate_kind"] == "ParitySolution":
                assert cert["solution_bits"] == expected_cert["solution_bits"], cid
            elif cert["certificate_kind"] == "Conjunction":
                conjunction_seen += 1
                assert cert["factor"]["rows"] == expected_cert["factor"]["rows"], cid
                assert cert["factor"]["inventory_len"] == expected_cert["factor"]["inventory_len"], cid
                assert cert["parity"]["solution_bits"] == expected_cert["parity"]["solution_bits"], cid
            else:
                pytest.fail(f"{cid}: unexpected certificate_kind {cert['certificate_kind']}")
        else:
            rec = decision["receipt"]
            assert rec["stage"] == label["expected_stage"], cid
            assert rec["reason_variant"] == label["expected_reason_variant"], cid
            assert objection.blocking is True, cid
            assert objection.failure_class == label["expected_reason_variant"], cid
            if rec["stage"] == "STAGE_A":
                assert rec["reason"]["code"] == label["expected_code"], cid
                assert "obstruction" not in rec["reason"], cid
            else:
                obs = rec["reason"]["obstruction"]
                expected_cert = label["expected_certificate"]
                if rec["reason_variant"] == "SemanticObstruction::ReportResidue":
                    stage_b_residue_seen += 1
                    for field in (
                        "left_index",
                        "right_index",
                        "left_record_id",
                        "right_record_id",
                        "shared_report",
                        "left_readout",
                        "right_readout",
                    ):
                        assert obs[field] == expected_cert[field], f"{cid}.{field}"
                elif rec["reason_variant"] == "SemanticObstruction::ParityDualMask":
                    stage_b_parity_seen += 1
                    assert obs["mask_bits"] == expected_cert["mask_bits"], cid
                    assert obs["active_row_indices"] == expected_cert["active_row_indices"], cid
                else:
                    pytest.fail(f"{cid}: unexpected Stage B reason_variant {rec['reason_variant']}")

    assert fp == 0
    assert fn == 0
    assert tp == 21
    assert tn == 39
    assert tp + tn == 60
    assert conjunction_seen >= 1
    assert stage_b_residue_seen >= 10
    assert stage_b_parity_seen >= 5


def test_live_hella_and_controller_obstruction_to_repair_cycle_and_disk_tamper(tmp_path):
    check_rel = "checks/live_python_check.rs"
    check_full = tmp_path / check_rel
    check_full.parent.mkdir(parents=True, exist_ok=True)
    check_body = "fn live_py_check() { assert_eq!(2 * 3, 6); }\n"
    check_full.write_bytes(check_body.encode("utf-8"))
    check_sha = hashlib.sha256(check_body.encode("utf-8")).hexdigest()

    base_request = {
        "run_id": "py-live-repair-01",
        "task_scope": "scope-py-live",
        "pinned_dag_sha256": PINNED_DERIVATION_DAG_SHA256,
        "cache_hit": True,
        "pinned_inventory": [
            {
                "claim_id": "DER-PY-LIVE",
                "receipt_role": "primary",
                "task_scope": "scope-py-live",
                "check_path": check_rel,
                "expected_payload_sha256": check_sha,
            }
        ],
        "claims": [
            {
                "claim_id": "DER-PY-LIVE",
                "bucket": "DERIVED",
                "holds_on": ["S0_lean_core_host"],
                "receipt": {"check": check_rel, "sha256": check_sha},
                "receipt_role": "primary",
                "task_scope": "scope-py-live",
            }
        ],
        "links": [{"from": "OWE-01", "to": "DER-PY-LIVE"}],
        "task": {
            "kind": "ReportDescent",
            "report_table": {
                "records": [
                    {"record_id": "s_plus", "report": "mag:(1,1)", "readout": "energy:4"},
                    {"record_id": "s_minus", "report": "mag:(1,1)", "readout": "energy:0"},
                ]
            },
        },
        "allowed_channels": [
            {
                "channel_id": "total_norm",
                "rule_name": "allowed_catalog_channel",
                "values": {"s_plus": "2", "s_minus": "2"},
            },
            {
                "channel_id": "relative_sign",
                "rule_name": "allowed_catalog_channel",
                "values": {"s_plus": "+1", "s_minus": "-1"},
            },
        ],
    }

    controller = WolandBoutController()
    # Step 1: Conflicting table blocked at Stage B with checked MinResidue
    obj_blocked, dec_blocked = controller.evaluate_descent_gate(
        "cand-live-01", base_request, receipt_root=tmp_path
    )
    assert obj_blocked.blocking is True
    assert dec_blocked["summary_collapse_blocked"] is True
    assert dec_blocked["decision"] == "Refused"
    assert dec_blocked["receipt"]["stage"] == "STAGE_B"
    assert dec_blocked["receipt"]["reason_variant"] == "SemanticObstruction::ReportResidue"
    assert dec_blocked["receipt"]["schema_version"] == ABSTENTION_RECEIPT_TAG
    assert dec_blocked["receipt"]["authority_effect"] == "None"

    # Step 2: Live obstruction-to-repair cycle selects `relative_sign` -> FactorWitnessV1
    progress = controller.run_obstruction_to_repair_cycle(base_request, receipt_root=tmp_path)
    assert progress["schema_version"] == REPAIR_PROGRESS_TAG
    assert progress["authority_effect"] == "None"
    assert verify_repair_progress_envelope(progress)
    assert progress["strict_progress"] is True
    assert progress["initial_residue_count"] == "1"
    assert progress["refined_residue_count"] == "0"
    assert progress["selected_channel_id"] == "relative_sign"
    assert progress["refined_decision"]["decision"] == "Admitted"
    assert progress["refined_decision"]["certificate"]["certificate_kind"] == "ReportFactor"
    assert len(progress["refined_decision"]["certificate"]["rows"]) == 2

    # Step 3: Post-cache disk mutation MUST fail Stage A even with cache_hit=True
    check_full.write_bytes(b"fn live_py_check() { assert_eq!(2 * 3, 7); }\n")
    obj_mut, dec_mut = controller.evaluate_descent_gate(
        "cand-live-01", base_request, receipt_root=tmp_path
    )
    assert obj_mut.blocking is True
    assert dec_mut["receipt"]["stage"] == "STAGE_A"
    assert dec_mut["receipt"]["reason_variant"] == "ClaimOrBindingError"
    assert dec_mut["receipt"]["reason"]["code"] == "RECEIPT_BYTES_MUTATED"

    # Step 4: Post-cache disk deletion MUST fail Stage A with OperationalRefused
    check_full.unlink()
    obj_del, dec_del = controller.evaluate_descent_gate(
        "cand-live-01", base_request, receipt_root=tmp_path
    )
    assert obj_del.blocking is True
    assert dec_del["receipt"]["stage"] == "STAGE_A"
    assert dec_del["receipt"]["reason_variant"] == "OperationalRefused"
    assert dec_del["receipt"]["reason"]["code"] == "RECEIPT_BYTES_UNREADABLE"


def test_envelope_type_confusion_and_certificate_kind_binding_refusals(tmp_path):
    """Regression for verifier finding #1: an AbstentionReceiptV1 wrapped under
    `decision='Admitted'` or mismatched/injected `certificate_kind` MUST be rejected."""
    check_rel = "checks/tc_check.rs"
    check_full = tmp_path / check_rel
    check_full.parent.mkdir(parents=True, exist_ok=True)
    check_body = "fn tc() { assert_eq!(1, 1); }\n"
    check_full.write_bytes(check_body.encode("utf-8"))
    check_sha = hashlib.sha256(check_body.encode("utf-8")).hexdigest()

    def _req(task: dict) -> dict:
        return {
            "run_id": "tc-run-01",
            "task_scope": "scope-tc",
            "pinned_dag_sha256": PINNED_DERIVATION_DAG_SHA256,
            "cache_hit": False,
            "pinned_inventory": [
                {
                    "claim_id": "DER-TC",
                    "receipt_role": "primary",
                    "task_scope": "scope-tc",
                    "check_path": check_rel,
                    "expected_payload_sha256": check_sha,
                }
            ],
            "claims": [
                {
                    "claim_id": "DER-TC",
                    "bucket": "DERIVED",
                    "holds_on": ["S0_lean_core_host"],
                    "receipt": {"check": check_rel, "sha256": check_sha},
                    "receipt_role": "primary",
                    "task_scope": "scope-tc",
                }
            ],
            "links": [{"from": "OWE-01", "to": "DER-TC"}],
            "task": task,
        }

    hella = HellaDebateRole()
    refused = hella.evaluate_descent_gate(
        _req(
            {
                "kind": "ReportDescent",
                "report_table": {
                    "records": [
                        {"record_id": "r0", "report": "Q", "readout": "0"},
                        {"record_id": "r1", "report": "Q", "readout": "1"},
                    ]
                },
            }
        ),
        receipt_root=tmp_path,
    )
    admitted_factor = hella.evaluate_descent_gate(
        _req(
            {
                "kind": "ReportDescent",
                "report_table": {
                    "records": [{"record_id": "r0", "report": "Q", "readout": "0"}]
                },
            }
        ),
        receipt_root=tmp_path,
    )
    admitted_conj = hella.evaluate_descent_gate(
        _req(
            {
                "kind": "Conjunction",
                "report_table": {
                    "records": [{"record_id": "r0", "report": "Q", "readout": "0"}]
                },
                "parity_system": {"num_cols": "1", "rows": [["1"]], "rhs": ["0"]},
            }
        ),
        receipt_root=tmp_path,
    )
    repair_req = _req(
        {
            "kind": "ReportDescent",
            "report_table": {
                "records": [
                    {"record_id": "r0", "report": "Q", "readout": "0"},
                    {"record_id": "r1", "report": "Q", "readout": "1"},
                ]
            },
        }
    )
    repair_req["allowed_channels"] = [
        {"channel_id": "sep", "rule_name": "allowed", "values": {"r0": "a", "r1": "b"}}
    ]
    repair_progress = hella.run_obstruction_to_repair_cycle(repair_req, receipt_root=tmp_path)

    valid_abst = refused["receipt"]
    valid_factor = admitted_factor["certificate"]
    valid_conj = admitted_conj["certificate"]

    assert verify_gate_decision_envelope(refused) is True
    assert verify_gate_decision_envelope(admitted_factor) is True
    assert verify_gate_decision_envelope(admitted_conj) is True
    assert verify_repair_progress_envelope(repair_progress) is True

    # 1. Exact live repro: AbstentionReceiptV1 smuggled as Admitted certificate
    assert verify_gate_decision_envelope({"decision": "Admitted", "certificate": valid_abst}) is False
    assert (
        verify_gate_decision_envelope(
            {"decision": "Admitted", "certificate": {**valid_abst, "certificate_kind": "ReportFactor"}}
        )
        is False
    )

    # 2. Mismatched certificate_kind vs schema_version tag
    assert (
        verify_gate_decision_envelope(
            {"decision": "Admitted", "certificate": {**valid_factor, "certificate_kind": "ParitySolution"}}
        )
        is False
    )

    # 3. Missing certificate_kind on Admitted certificate must fail closed (never KeyError)
    factor_no_kind = {k: v for k, v in valid_factor.items() if k != "certificate_kind"}
    assert verify_gate_decision_envelope({"decision": "Admitted", "certificate": factor_no_kind}) is False

    class _ForgedNativePort:
        def invoke_runtime_with_file(self, action: str, payload: dict, *, file_action: str):
            return Ok(
                {
                    "success": True,
                    "result": {
                        "refusal": None,
                        "outcome": {"decision": "Admitted", "certificate": valid_abst},
                    },
                }
            )

    obj, dec = hella.screen_summary_collapse(
        "cand-forged", repair_req, receipt_root=tmp_path, native_port=_ForgedNativePort()
    )
    assert obj.blocking is True
    assert dec["decision"] == "Refused"
    assert dec["summary_collapse_blocked"] is True

    # 4. certificate_kind forbidden on Refused receipt, RepairProgressReceiptV1, and inner Conjunction fields
    assert (
        verify_gate_decision_envelope(
            {"decision": "Refused", "receipt": {**valid_abst, "certificate_kind": "ReportFactor"}}
        )
        is False
    )
    assert verify_gate_decision_envelope({"decision": "Refused", "receipt": factor_no_kind}) is False
    assert verify_repair_progress_envelope({**repair_progress, "certificate_kind": "ReportFactor"}) is False

    bad_conj_inner = {
        **valid_conj,
        "factor": {**valid_conj["factor"], "certificate_kind": "ReportFactor"},
    }
    assert verify_gate_decision_envelope({"decision": "Admitted", "certificate": bad_conj_inner}) is False


def test_hella_request_binding_and_required_field_refusals(tmp_path):
    """Regressions for Finding 4: bind positive certificates to exact request inputs
    and reject validly hashed envelopes missing required witness/identity fields."""
    check_rel = "checks/f4_check.rs"
    check_full = tmp_path / check_rel
    check_full.parent.mkdir(parents=True, exist_ok=True)
    check_body = "fn f4() { assert_eq!(2 + 2, 4); }\n"
    check_full.write_bytes(check_body.encode("utf-8"))
    check_sha = hashlib.sha256(check_body.encode("utf-8")).hexdigest()

    def _mk_req(run_id: str, scope: str, task: dict) -> dict:
        return {
            "run_id": run_id,
            "task_scope": scope,
            "pinned_dag_sha256": PINNED_DERIVATION_DAG_SHA256,
            "cache_hit": False,
            "pinned_inventory": [
                {
                    "claim_id": "DER-F4",
                    "receipt_role": "primary",
                    "task_scope": scope,
                    "check_path": check_rel,
                    "expected_payload_sha256": check_sha,
                }
            ],
            "claims": [
                {
                    "claim_id": "DER-F4",
                    "bucket": "DERIVED",
                    "holds_on": ["S0_lean_core_host"],
                    "receipt": {"check": check_rel, "sha256": check_sha},
                    "receipt_role": "primary",
                    "task_scope": scope,
                }
            ],
            "links": [{"from": "OWE-01", "to": "DER-F4"}],
            "task": task,
        }

    class _ReplayNativePort:
        def __init__(self, canned: dict) -> None:
            self._canned = canned

        def invoke_runtime_with_file(self, action: str, payload: dict, *, file_action: str):
            return Ok({"success": True, "result": {"refusal": None, "outcome": self._canned}})

    hella = HellaDebateRole()
    clean_req = _mk_req(
        "run-f4-same",
        "scope-f4-same",
        {
            "kind": "ReportDescent",
            "report_table": {
                "records": [{"record_id": "r0", "report": "R0", "readout": "A0"}]
            },
        },
    )
    clean_decision = hella.evaluate_descent_gate(clean_req, receipt_root=tmp_path)
    assert verify_gate_decision_matches_request(clean_decision, clean_req) is True

    # Scenario 1: Different run_id / task_scope -> refused and blocked
    other_run_req = _mk_req(
        "run-f4-OTHER",
        "scope-f4-OTHER",
        clean_req["task"],
    )
    assert verify_gate_decision_matches_request(clean_decision, other_run_req) is False
    with pytest.raises(ValueError, match="DESCENT_GATE_REQUEST_MISMATCH"):
        hella.evaluate_descent_gate(
            other_run_req,
            receipt_root=tmp_path,
            native_port=_ReplayNativePort(clean_decision),
        )
    obj1, dec1 = hella.screen_summary_collapse(
        "cand-s1",
        other_run_req,
        receipt_root=tmp_path,
        native_port=_ReplayNativePort(clean_decision),
    )
    assert obj1.blocking is True
    assert dec1["summary_collapse_blocked"] is True

    # Scenario 2: Conjunction request receiving ReportFactor-only certificate -> refused and blocked
    conj_req = _mk_req(
        "run-f4-same",
        "scope-f4-same",
        {
            "kind": "Conjunction",
            "report_table": clean_req["task"]["report_table"],
            "parity_system": {"num_cols": "1", "rows": [["1"]], "rhs": ["0"]},
        },
    )
    assert verify_gate_decision_matches_request(clean_decision, conj_req) is False
    with pytest.raises(ValueError, match="DESCENT_GATE_REQUEST_MISMATCH"):
        hella.evaluate_descent_gate(
            conj_req,
            receipt_root=tmp_path,
            native_port=_ReplayNativePort(clean_decision),
        )
    obj2, dec2 = hella.screen_summary_collapse(
        "cand-s2",
        conj_req,
        receipt_root=tmp_path,
        native_port=_ReplayNativePort(clean_decision),
    )
    assert obj2.blocking is True
    assert dec2["summary_collapse_blocked"] is True

    # Scenario 3: Same run_id & task_scope with colliding table {R0->A0, R0->A1} receiving
    # prior collision-free certificate -> refused via task_input_sha256 mismatch and blocked!
    colliding_same_id_req = _mk_req(
        "run-f4-same",
        "scope-f4-same",
        {
            "kind": "ReportDescent",
            "report_table": {
                "records": [
                    {"record_id": "r0", "report": "R0", "readout": "A0"},
                    {"record_id": "r1", "report": "R0", "readout": "A1"},
                ]
            },
        },
    )
    assert verify_gate_decision_matches_request(clean_decision, colliding_same_id_req) is False
    with pytest.raises(ValueError, match="DESCENT_GATE_REQUEST_MISMATCH"):
        hella.evaluate_descent_gate(
            colliding_same_id_req,
            receipt_root=tmp_path,
            native_port=_ReplayNativePort(clean_decision),
        )
    obj3, dec3 = hella.screen_summary_collapse(
        "cand-s3",
        colliding_same_id_req,
        receipt_root=tmp_path,
        native_port=_ReplayNativePort(clean_decision),
    )
    assert obj3.blocking is True
    assert dec3["summary_collapse_blocked"] is True

    # Scenario 4: Validly hashed envelope missing witness/identity fields -> rejected!
    stripped_body = {
        "schema_version": FACTOR_WITNESS_TAG,
        "authority_effect": "None",
    }
    stripped_env = {
        **stripped_body,
        "certificate_kind": "ReportFactor",
        "envelope_sha256": domain_separated_envelope_sha256(FACTOR_WITNESS_TAG, stripped_body),
    }
    stripped_decision = {"decision": "Admitted", "certificate": stripped_env}
    assert verify_gate_decision_envelope(stripped_decision) is False
    obj4, dec4 = hella.screen_summary_collapse(
        "cand-s4",
        clean_req,
        receipt_root=tmp_path,
        native_port=_ReplayNativePort(stripped_decision),
    )
    assert obj4.blocking is True
    assert dec4["summary_collapse_blocked"] is True


def test_controller_run_scene_blocks_persistence_on_report_collision(tmp_path):
    """Regression for Finding 1c: WolandBoutController.run_scene() blocks receipt
    persistence on report collision and fails closed when require_descent_gate=True."""
    check_rel = "checks/scene_check.rs"
    check_full = tmp_path / check_rel
    check_full.parent.mkdir(parents=True, exist_ok=True)
    check_body = "fn scene_check() { assert_eq!(3, 3); }\n"
    check_full.write_bytes(check_body.encode("utf-8"))
    check_sha = hashlib.sha256(check_body.encode("utf-8")).hexdigest()

    controller = WolandBoutController()
    scenes = controller.list_scenes()
    assert scenes, "expected canonical scenes"
    scene_id = scenes[0].id

    def _scene_req(records: list[dict]) -> dict:
        return {
            "run_id": "scene-gate-01",
            "task_scope": "scope-scene",
            "pinned_dag_sha256": PINNED_DERIVATION_DAG_SHA256,
            "cache_hit": False,
            "pinned_inventory": [
                {
                    "claim_id": "DER-SCENE",
                    "receipt_role": "primary",
                    "task_scope": "scope-scene",
                    "check_path": check_rel,
                    "expected_payload_sha256": check_sha,
                }
            ],
            "claims": [
                {
                    "claim_id": "DER-SCENE",
                    "bucket": "DERIVED",
                    "holds_on": ["S0_lean_core_host"],
                    "receipt": {"check": check_rel, "sha256": check_sha},
                    "receipt_role": "primary",
                    "task_scope": "scope-scene",
                }
            ],
            "links": [{"from": "OWE-01", "to": "DER-SCENE"}],
            "task": {"kind": "ReportDescent", "report_table": {"records": records}},
        }

    # 1. Colliding report table -> blocks save_receipt, marks DESCENT_GATE_BLOCKED!
    blocked_dir = tmp_path / "blocked_out"
    blocked_receipt = controller.run_scene(
        scene_id,
        save_receipt=True,
        target_dir=blocked_dir,
        descent_request=_scene_req(
            [
                {"record_id": "r0", "report": "Q0", "readout": "A0"},
                {"record_id": "r1", "report": "Q0", "readout": "A1"},
            ]
        ),
        receipt_root=tmp_path,
    )
    assert blocked_receipt is not None
    assert blocked_receipt.licensing_verdict == "DESCENT_GATE_BLOCKED"
    assert blocked_receipt.licensing_token is None
    assert blocked_receipt.carrier_out["summary_collapse_blocked"] is True
    assert blocked_receipt.carrier_out["descent_gate"]["decision"] == "Refused"
    assert not blocked_dir.exists() or not any(blocked_dir.iterdir())

    # 2. require_descent_gate=True without descent_request -> fails closed without writing!
    req_dir = tmp_path / "required_out"
    with pytest.raises(ValueError, match="DESCENT_GATE_REQUIRED"):
        controller.run_scene(
            scene_id,
            save_receipt=True,
            target_dir=req_dir,
            require_descent_gate=True,
        )
    assert not req_dir.exists()

    # 3. Valid factor -> admits and persists scene receipt cleanly!
    ok_dir = tmp_path / "admitted_out"
    ok_receipt = controller.run_scene(
        scene_id,
        save_receipt=True,
        target_dir=ok_dir,
        descent_request=_scene_req(
            [
                {"record_id": "r0", "report": "Q0", "readout": "A0"},
                {"record_id": "r1", "report": "Q0", "readout": "A0"},
            ]
        ),
        receipt_root=tmp_path,
    )
    assert ok_receipt is not None
    assert ok_receipt.carrier_out["summary_collapse_blocked"] is False
    assert ok_receipt.carrier_out["descent_gate"]["decision"] == "Admitted"
    assert ok_dir.exists() and any(ok_dir.iterdir())


# ---------------------------------------------------------------------------
# Round-2 review regressions (PR #1715)
# ---------------------------------------------------------------------------


def _r2_check(tmp_path: Path) -> tuple[str, str]:
    check_rel = "checks/r2_py_check.rs"
    check_full = tmp_path / check_rel
    check_full.parent.mkdir(parents=True, exist_ok=True)
    body = "fn r2_py() { assert_eq!(9, 9); }\n"
    check_full.write_bytes(body.encode("utf-8"))
    return check_rel, hashlib.sha256(body.encode("utf-8")).hexdigest()


def _r2_req(check_rel: str, check_sha: str, task: dict, run_id: str = "r2-py-run") -> dict:
    return {
        "run_id": run_id,
        "task_scope": "scope-r2-py",
        "pinned_dag_sha256": PINNED_DERIVATION_DAG_SHA256,
        "cache_hit": False,
        "pinned_inventory": [
            {
                "claim_id": "DER-R2-PY",
                "receipt_role": "primary",
                "task_scope": "scope-r2-py",
                "check_path": check_rel,
                "expected_payload_sha256": check_sha,
            }
        ],
        "claims": [
            {
                "claim_id": "DER-R2-PY",
                "bucket": "DERIVED",
                "holds_on": ["S0_lean_core_host"],
                "receipt": {"check": check_rel, "sha256": check_sha},
                "receipt_role": "primary",
                "task_scope": "scope-r2-py",
            }
        ],
        "links": [{"from": "OWE-01", "to": "DER-R2-PY"}],
        "task": task,
    }


class _R2ReplayNativePort:
    def __init__(self, canned: dict) -> None:
        self._canned = canned

    def invoke_runtime_with_file(self, action: str, payload: dict, *, file_action: str):
        return Ok({"success": True, "result": {"refusal": None, "outcome": self._canned}})


def test_r2_request_sha256_blocks_replay_across_five_stage_a_mutations(tmp_path):
    """Item 3: a valid Admitted decision replayed unchanged against any single-field
    Stage A mutation of its request must be refused (full request commitment)."""
    check_rel, check_sha = _r2_check(tmp_path)
    clean = _r2_req(
        check_rel,
        check_sha,
        {
            "kind": "ReportDescent",
            "report_table": {"records": [{"record_id": "r0", "report": "R0", "readout": "A0"}]},
        },
    )
    hella = HellaDebateRole()
    decision = hella.evaluate_descent_gate(clean, receipt_root=tmp_path)
    assert decision["decision"] == "Admitted"
    # Rust and Python compute the identical commitment over the normalized request.
    assert decision["certificate"]["request_sha256"] == compute_request_sha256(clean)
    assert verify_gate_decision_matches_request(decision, clean) is True
    # Advisory cache_hit and raw receipt_files are excluded from the commitment.
    assert compute_request_sha256({**clean, "cache_hit": True, "receipt_files": {}}) == (
        compute_request_sha256(clean)
    )

    def _mutate(fn):
        req = json.loads(json.dumps(clean))
        fn(req)
        return req

    mutants = {
        "removed_provider_link": _mutate(lambda r: r.__setitem__("links", [])),
        "empty_holds_on": _mutate(lambda r: r["claims"][0].__setitem__("holds_on", [])),
        "slot_task_scope": _mutate(
            lambda r: r["pinned_inventory"][0].__setitem__("task_scope", "scope-other")
        ),
        "receipt_check": _mutate(
            lambda r: r["claims"][0]["receipt"].__setitem__("check", "checks/other.rs")
        ),
        "receipt_removed": _mutate(lambda r: r["claims"][0].__setitem__("receipt", None)),
    }
    for name, mutant in mutants.items():
        assert compute_request_sha256(mutant) != compute_request_sha256(clean), name
        assert verify_gate_decision_matches_request(decision, mutant) is False, name
        with pytest.raises(ValueError, match="DESCENT_GATE_REQUEST_MISMATCH"):
            hella.evaluate_descent_gate(
                mutant, receipt_root=tmp_path, native_port=_R2ReplayNativePort(decision)
            )
        objection, screened = hella.screen_summary_collapse(
            f"cand-{name}",
            mutant,
            receipt_root=tmp_path,
            native_port=_R2ReplayNativePort(decision),
        )
        assert objection.blocking is True, name
        assert screened["summary_collapse_blocked"] is True, name

    # A refusal envelope is bound the same way.
    colliding = _r2_req(
        check_rel,
        check_sha,
        {
            "kind": "ReportDescent",
            "report_table": {
                "records": [
                    {"record_id": "r0", "report": "Q", "readout": "0"},
                    {"record_id": "r1", "report": "Q", "readout": "1"},
                ]
            },
        },
    )
    refused = hella.evaluate_descent_gate(colliding, receipt_root=tmp_path)
    assert refused["receipt"]["request_sha256"] == compute_request_sha256(colliding)
    assert verify_gate_decision_matches_request(refused, mutants["empty_holds_on"]) is False


def test_r2_automatic_repair_receipt_cannot_be_replayed_against_other_tasks(tmp_path):
    """Item 4: repair receipts commit to the initial request, the full selected channel,
    and the refined request; replay against a different task or parity system fails."""
    check_rel, check_sha = _r2_check(tmp_path)
    hella = HellaDebateRole()
    initial = _r2_req(
        check_rel,
        check_sha,
        {
            "kind": "ReportDescent",
            "report_table": {
                "records": [
                    {"record_id": "r0", "report": "Q", "readout": "A"},
                    {"record_id": "r1", "report": "Q", "readout": "B"},
                ]
            },
        },
    )
    progress = hella.run_obstruction_to_repair_cycle(initial, receipt_root=tmp_path)
    assert progress["schema_version"] == REPAIR_PROGRESS_TAG
    assert progress["selected_channel"]["channel_id"] == "auto_alternating_bit"
    assert progress["initial_request_sha256"] == compute_request_sha256(initial)
    assert verify_repair_progress_matches_request(progress, initial) is True

    other = _r2_req(
        check_rel,
        check_sha,
        {
            "kind": "ReportDescent",
            "report_table": {"records": [{"record_id": "x0", "report": "other", "readout": "Z"}]},
        },
    )
    assert verify_repair_progress_matches_request(progress, other) is False
    with pytest.raises(ValueError, match="DESCENT_GATE_REQUEST_MISMATCH"):
        hella.run_obstruction_to_repair_cycle(
            other, receipt_root=tmp_path, native_port=_R2ReplayNativePort(progress)
        )

    # Tampering with the embedded selected_channel breaks the envelope / channel digest.
    tampered = {**progress, "selected_channel": {**progress["selected_channel"], "values": {}}}
    assert verify_repair_progress_envelope(tampered) is False

    # Conjunction: the same table with a different parity system must not accept the receipt.
    conj = _r2_req(
        check_rel,
        check_sha,
        {
            "kind": "Conjunction",
            "report_table": initial["task"]["report_table"],
            "parity_system": {"num_cols": "1", "rows": [["1"]], "rhs": ["0"]},
        },
    )
    conj_progress = hella.run_obstruction_to_repair_cycle(conj, receipt_root=tmp_path)
    assert verify_repair_progress_matches_request(conj_progress, conj) is True
    conj_mutated = json.loads(json.dumps(conj))
    conj_mutated["task"]["parity_system"] = {"num_cols": "1", "rows": [["1"]], "rhs": ["1"]}
    assert verify_repair_progress_matches_request(conj_progress, conj_mutated) is False
    with pytest.raises(ValueError, match="DESCENT_GATE_REQUEST_MISMATCH"):
        hella.run_obstruction_to_repair_cycle(
            conj_mutated, receipt_root=tmp_path, native_port=_R2ReplayNativePort(conj_progress)
        )


def test_r2_allowed_channels_policy_is_explicit(tmp_path):
    """Item 5: absent -> automatic; [] -> NO_ALLOWED_SEPARATING_CHANNEL; non-array -> refused."""
    check_rel, check_sha = _r2_check(tmp_path)
    hella = HellaDebateRole()
    base = _r2_req(
        check_rel,
        check_sha,
        {
            "kind": "ReportDescent",
            "report_table": {
                "records": [
                    {"record_id": "r0", "report": "Q", "readout": "A"},
                    {"record_id": "r1", "report": "Q", "readout": "B"},
                ]
            },
        },
    )
    assert parse_allowed_channels_policy(base) == ("automatic", None)

    empty = {**base, "allowed_channels": []}
    refused = hella.run_obstruction_to_repair_cycle(empty, receipt_root=tmp_path)
    assert refused["decision"] == "Refused"
    assert refused["receipt"]["reason"]["code"] == "NO_ALLOWED_SEPARATING_CHANNEL"

    for malformed in ({}, None, "auto"):
        bad = {**base, "allowed_channels": malformed}
        with pytest.raises(ValueError, match="ALLOWED_CHANNELS_INVALID"):
            hella.run_obstruction_to_repair_cycle(bad, receipt_root=tmp_path)
    # The Rust wire decoder refuses the malformed catalog independently of the Python check.
    port = get_native_support_port()
    reply = invoke_native(
        port,
        "descent_gate_repair_cycle",
        request_json=canonical_jcs_bytes({**base, "allowed_channels": {}}).decode("utf-8"),
        receipt_root=str(tmp_path),
    )
    assert not isinstance(reply, Ok)


def test_r2_controller_binds_screening_to_protected_scene_output(tmp_path, monkeypatch):
    """Item 1: the scene output's report records are the protected output; a substituted
    report_table (empty or an unrelated passing row) blocks persistence."""
    check_rel, check_sha = _r2_check(tmp_path)
    controller = WolandBoutController()
    scene_id = controller.list_scenes()[0].id
    original_execute = controller.use_case.execute_scene
    colliding_records = [
        {"record_id": "r0", "report": "same-summary", "readout": "0"},
        {"record_id": "r1", "report": "same-summary", "readout": "1"},
    ]
    scene_records = {"value": colliding_records}

    def _execute_with_records(scene, selected_roles=None):
        receipt = original_execute(scene, selected_roles=selected_roles)
        return replace(
            receipt, carrier_out={**receipt.carrier_out, "report_records": scene_records["value"]}
        )

    monkeypatch.setattr(controller.use_case, "execute_scene", _execute_with_records)

    for idx, substituted in enumerate(
        ([], [{"record_id": "x0", "report": "other", "readout": "Z"}])
    ):
        out_dir = tmp_path / f"blocked_{idx}"
        receipt = controller.run_scene(
            scene_id,
            save_receipt=True,
            target_dir=out_dir,
            descent_request=_r2_req(
                check_rel,
                check_sha,
                {"kind": "ReportDescent", "report_table": {"records": substituted}},
            ),
            receipt_root=tmp_path,
        )
        assert receipt is not None
        assert receipt.licensing_verdict == "DESCENT_GATE_BLOCKED"
        assert receipt.licensing_token is None
        assert receipt.carrier_out["summary_collapse_blocked"] is True
        gate = receipt.carrier_out["descent_gate"]
        assert gate["decision"] == "Refused"
        assert gate["receipt"]["reason"]["code"] == "DESCENT_TASK_OUTPUT_MISMATCH"
        assert not out_dir.exists() or not any(out_dir.iterdir())

    # A task without report_table is derived from the protected output and screens the collision.
    derived_dir = tmp_path / "derived"
    derived = controller.run_scene(
        scene_id,
        save_receipt=True,
        target_dir=derived_dir,
        descent_request=_r2_req(check_rel, check_sha, {"kind": "ReportDescent"}),
        receipt_root=tmp_path,
    )
    assert derived.carrier_out["descent_gate"]["receipt"]["reason_variant"] == (
        "SemanticObstruction::ReportResidue"
    )
    assert not derived_dir.exists() or not any(derived_dir.iterdir())

    # A scene output without collisions, screened with its own records, persists.
    scene_records["value"] = [{"record_id": "r0", "report": "solo", "readout": "0"}]
    ok_dir = tmp_path / "admitted"
    ok = controller.run_scene(
        scene_id,
        save_receipt=True,
        target_dir=ok_dir,
        descent_request=_r2_req(
            check_rel,
            check_sha,
            {"kind": "ReportDescent", "report_table": {"records": scene_records["value"]}},
        ),
        receipt_root=tmp_path,
    )
    assert ok.carrier_out["descent_gate"]["decision"] == "Admitted"
    assert ok_dir.exists() and any(ok_dir.iterdir())
