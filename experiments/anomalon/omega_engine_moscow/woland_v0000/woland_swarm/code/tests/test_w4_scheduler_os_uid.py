"""W4 receipts: scheduler intervals, binary names, OS seam, UID parity.

AuthorityEffect: None.
authorized_by: None.
"""

from __future__ import annotations

import sys
from pathlib import Path

_CODE_ROOT = Path(__file__).resolve().parents[1]
if str(_CODE_ROOT) not in sys.path:
    sys.path.insert(0, str(_CODE_ROOT))

from woland_swarm.w4_receipts import (
    binary_discovery_receipt,
    os_seam_receipt,
    repo_root,
    scheduler_receipt,
    stack_census,
    uid_parity,
    uid_parity_receipt,
)


def test_uid_parity_fails_on_a_dangling_or_unmapped_uid() -> None:
    checks = "exploit:kept defense:kept"
    cog = "exploit:kept defense:kept"
    assert uid_parity({"exploit:kept": "defense:kept"}, checks, cog)["status"] == "PASS"
    dangling = uid_parity({"exploit:kept": "defense:missing"}, checks, cog)
    assert dangling["status"] == "FAIL"
    assert dangling["dangling"] == ["defense:missing"]
    unmapped = uid_parity({"exploit:open": ""}, checks, cog)
    assert unmapped["status"] == "FAIL"
    assert unmapped["unmapped"] == ["exploit:open"]


def test_shared_scheduler_keeps_distinct_counts_when_kl_breaks() -> None:
    census = stack_census()
    receipt = scheduler_receipt()
    assert receipt["authority_effect"] == "None"
    assert receipt["authorized_by"] == "None"
    assert receipt["max_parallelism"] == 1
    assert "N=1" in receipt["parallelism_above_one_refusal"]
    assert receipt["counts"] == {name: len(labels) for name, labels in census.items()}
    assert len(set(receipt["counts"].values())) > 1
    assert receipt["counts"]["wf_research_pfp_acts"] != receipt["counts"]["wf_research_pfp_packets"]
    assert receipt["counts"]["teamwork_panel"] not in (11, 12)
    assert receipt["lengths_11_or_12"] == []
    assert receipt["ddc_alphabet_source_present"] is False
    assert receipt["stage_counts_merged"] is False
    assert receipt["merge_refused_because"] == "kl_interval_does_not_hold"
    intervals = receipt["intervals"]
    assert intervals["flow_interval_holds"] is True
    assert intervals["kl_interval_holds"] is False
    assert intervals["legacy_admits_one_tenth"] is True
    assert intervals["one_tenth_below_kl_low"] is True
    assert intervals["source_profile_code"] == "INTERGATE_NATIVE_REQUIRED"
    assert intervals["kl_low"] == "3/20"
    assert intervals["kl_high"] == "7/2"
    for item in receipt["replays"]:
        labels = census[item["name"]]
        assert item["max_parallelism"] == 1
        assert item["stage_count"] == len(labels)
        assert item["final_scene_id"] == labels[-1]
        assert item["terminal_status"] == "RUNNING"
        assert item["scene_steps"] == len(labels) - 1


def test_binary_names_are_not_the_sidecar_receipt() -> None:
    receipt = binary_discovery_receipt(repo_root())
    assert receipt["code"] == "NATIVE_BINARY_CHANGED"
    assert receipt["receipt_binary_name"] == "pfp-native-sidecar-host.exe"
    assert receipt["omega_sandbox_bin_names"] == ["omega-sandbox-run"]
    assert receipt["symbol_host_bin_names"] == []
    assert receipt["symbol_host_package"] == "engine_symbol_host_runtime"
    assert receipt["hashes_compared"] is False


def test_os_seam_maps_to_task_envelope_without_world_c() -> None:
    receipt = os_seam_receipt(repo_root())
    assert receipt["task_envelope_schema"] == "core.oeos.task-envelope.v1"
    assert receipt["task_envelope_type"] == "TaskEnvelopeV1"
    assert "encrypted_request_ref" in receipt["task_envelope_fields"]
    assert "task_id" in receipt["task_envelope_fields"]
    assert receipt["cas_type"] == "EncryptedArtifactCas"
    assert receipt["dpapi_protector_id"] == "windows-dpapi-current-user.v1"
    assert receipt["dpapi_fixture_only"] is False
    assert receipt["anomalon_workspace_members"] == []
    assert receipt["world_c_added"] is False


def test_ig09_countermeasure_uids_are_dangling() -> None:
    receipt = uid_parity_receipt(repo_root())
    assert receipt["cited_countermeasure_uids"]
    assert receipt["status"] == "FAIL"
    assert receipt["dangling"]
    assert set(receipt["dangling"]) == set(receipt["cited_countermeasure_uids"])
