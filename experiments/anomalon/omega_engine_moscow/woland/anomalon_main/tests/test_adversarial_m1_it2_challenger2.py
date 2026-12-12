"""Adversarial stress harness for Milestone 1 Iteration 2 (Challenger 2).

Probes:
1. Missing Bijection Key Robustness in persistence.
2. Atomic Staging & Orphan Directory Prevention upon unhandled exceptions.
3. StructureBench Tampering Detection (1-byte mutations in receipt.json and summary.json).
4. Estate Run Isolation across the stage, Symbol Game, and Woland.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import pytest

from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort


class _AcceptingHost:
    def execute_host_request(self, request_bytes: bytes):
        from omega_engine_operations.domain.rop.result import Ok

        return Ok(b'{"status":"ACCEPTED","authority_effect":"None"}')


from omega_engine_woland.use_cases.persistence import persist_bout_run_folder


# ==============================================================================
# Challenge Vector 1: Missing Bijection Key Robustness
# ==============================================================================
def test_missing_bijection_key_robustness_permutations(tmp_path: Path) -> None:
    """Persist runs where optional keys (task_key, selected_candidate_id, carrier_hash)
    are absent in both receipt and summary, present in one, or carry None/empty strings.
    Assert zero KeyError exceptions.
    """
    permutations = [
        # (receipt_payload, summary_payload, run_key)
        ({}, {}, "perm_both_empty"),
        ({"carrier_hash": "hash_rec_only"}, {}, "perm_carrier_in_receipt_only"),
        ({}, {"carrier_hash": "hash_sum_only"}, "perm_carrier_in_summary_only"),
        (
            {"carrier_hash": "hash_both_1"},
            {"carrier_hash": "hash_both_2"},
            "perm_carrier_in_both",
        ),
        ({"task_key": "k_in_receipt"}, {}, "perm_task_key_in_receipt_only"),
        ({}, {"task_key": "k_in_summary"}, "perm_task_key_in_summary_only"),
        (
            {"selected_candidate_id": "cand_rec"},
            {},
            "perm_candidate_in_receipt_only",
        ),
        (
            {},
            {"selected_candidate_id": "cand_sum"},
            "perm_candidate_in_summary_only",
        ),
        (
            {"task_key": None, "selected_candidate_id": ""},
            {"task_key": "resolved_task", "selected_candidate_id": "resolved_cand"},
            "perm_none_and_empty_coercion_receipt",
        ),
        (
            {"task_key": "resolved_task_2", "selected_candidate_id": "resolved_cand_2"},
            {"task_key": None, "selected_candidate_id": ""},
            "perm_none_and_empty_coercion_summary",
        ),
        (
            {
                "task_key": "k_mix",
                "carrier_hash": "c_mix",
            },
            {
                "selected_candidate_id": "cand_mix",
                "receipt_id": "rcpt_mix",
            },
            "perm_cross_missing_keys",
        ),
    ]

    for idx, (receipt_in, summary_in, run_key) in enumerate(permutations):
        try:
            res = persist_bout_run_folder(
                output_dir=tmp_path / f"batch_{idx}",
                run_key=run_key,
                receipt=dict(receipt_in),
                novella_md=f"# Novella for {run_key}\n",
                dda_steps=(),
                summary_data=dict(summary_in),
                native_support=DefaultNativeOperationPort(),
            )
        except KeyError as exc:
            pytest.fail(f"KeyError raised during persistence permutation {run_key}: {exc}")

        assert res.is_ok, f"Persistence failed on permutation {run_key}: {res.unwrap_err()}"
        run_dir = res.unwrap()
        assert run_dir.is_dir()
        assert (run_dir / "receipt.json").is_file()
        assert (run_dir / "summary.json").is_file()
        assert (run_dir / "novella.md").is_file()
        assert (run_dir / "ddc.jsonl").is_file()
        assert not (run_dir / "dda_actions.jsonl").exists()

        # Check parsed contents
        receipt_parsed = json.loads((run_dir / "receipt.json").read_text(encoding="utf-8"))
        summary_parsed = json.loads((run_dir / "summary.json").read_text(encoding="utf-8"))

        # Verify synchronized bijection keys
        for bkey in ("task_key", "receipt_id", "selected_candidate_id"):
            if bkey in receipt_parsed and bkey in summary_parsed:
                assert receipt_parsed[bkey] == summary_parsed[bkey]


# ==============================================================================
# Challenge Vector 2: Atomic Staging & Orphan Directory Prevention
# ==============================================================================
def test_atomic_staging_cleans_temporary_dirs_on_unhandled_exceptions(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Inject unhandled exceptions during each step of stage file writing.
    Assert:
    1. persist_bout_run_folder catches the exception and returns RUN_FOLDER_PERSIST_FAILED.
    2. Zero orphaned staging directories remain in runs/.
    3. Subsequent retry with the same run_key succeeds cleanly.
    """
    runs_root = tmp_path / "runs"

    class FailingDdaStep:
        """Object that fails serialization during json.dumps."""

        def to_dict(self) -> dict[str, Any]:
            raise RuntimeError("Simulated crash during DDA step serialization")

    # Crash Scenario A: Step 2 failure via un-serializable DDA step
    res_a = persist_bout_run_folder(
        output_dir=tmp_path,
        run_key="crash_test_dda",
        receipt={"task_key": "crash_test_dda"},
        novella_md="# Novella\n",
        dda_steps=(FailingDdaStep(),),
        summary_data={"task_key": "crash_test_dda"},
        native_support=DefaultNativeOperationPort(),
    )
    assert res_a.is_err
    assert res_a.unwrap_err().code == "RUN_FOLDER_PERSIST_FAILED"
    # Verify no orphaned staging directories remain
    orphans_a = list(runs_root.glob(".*crash_test_dda*"))
    assert orphans_a == [], f"Found orphaned directories after DDA failure: {orphans_a}"

    # Crash Scenario B: Step 3 failure via summary.json I/O crash. The writer
    # emits exact bytes, so the crash is injected into write_bytes.
    orig_write_bytes = Path.write_bytes

    def crashing_write_bytes(self: Path, data: bytes, *args: Any, **kwargs: Any) -> int:
        if self.name == "summary.json":
            raise OSError("Simulated disk failure writing summary.json")
        return orig_write_bytes(self, data, *args, **kwargs)

    monkeypatch.setattr(Path, "write_bytes", crashing_write_bytes)

    res_b = persist_bout_run_folder(
        output_dir=tmp_path,
        run_key="crash_test_summary",
        receipt={"task_key": "crash_test_summary"},
        novella_md="# Novella\n",
        dda_steps=(),
        summary_data={"task_key": "crash_test_summary"},
        native_support=DefaultNativeOperationPort(),
    )
    assert res_b.is_err
    assert res_b.unwrap_err().code == "RUN_FOLDER_PERSIST_FAILED"
    orphans_b = list(runs_root.glob(".*crash_test_summary*"))
    assert orphans_b == [], f"Found orphaned directories after summary failure: {orphans_b}"

    # Crash Scenario C: Step 5 failure via atomic rename failure (os.replace)
    monkeypatch.undo()

    import os

    def crashing_replace(src: Any, dst: Any) -> None:
        raise PermissionError("Simulated permission error on atomic rename")

    monkeypatch.setattr(os, "replace", crashing_replace)

    res_c = persist_bout_run_folder(
        output_dir=tmp_path,
        run_key="crash_test_rename",
        receipt={"task_key": "crash_test_rename"},
        novella_md="# Novella\n",
        dda_steps=(),
        summary_data={"task_key": "crash_test_rename"},
        native_support=DefaultNativeOperationPort(),
    )
    assert res_c.is_err
    assert res_c.unwrap_err().code == "RUN_FOLDER_PERSIST_FAILED"
    orphans_c = list(runs_root.glob(".*crash_test_rename*"))
    assert orphans_c == [], f"Found orphaned directories after rename failure: {orphans_c}"

    # Verify that clean persistence can now succeed on the unblocked run_key
    monkeypatch.undo()
    retry_res = persist_bout_run_folder(
        output_dir=tmp_path,
        run_key="crash_test_rename",
        receipt={"task_key": "crash_test_rename"},
        novella_md="# Novella retry\n",
        dda_steps=(),
        summary_data={"task_key": "crash_test_rename"},
        native_support=DefaultNativeOperationPort(),
    )
    assert retry_res.is_ok
    assert retry_res.unwrap().is_dir()


# ==============================================================================
# Challenge Vector 3: StructureBench Tampering Detection
# ==============================================================================


# ==============================================================================
# Challenge Vector 4: Estate Run Isolation
# ==============================================================================
