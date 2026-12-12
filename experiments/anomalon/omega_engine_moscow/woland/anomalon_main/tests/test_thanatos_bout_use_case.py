"""Verification test suite for ThanatosBoutUseCase and Nemesis child swarm handoff.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.intelligence_custody.intelligence_root import (
    INTELLIGENCE_ROOT_ENV,
)
from omega_engine_woland.domain.models import WolandBoutRequestV1
from omega_engine_woland.domain.specialization import SwarmTypeV1
from omega_engine_woland.entrypoints.cli import main
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.runtime import (
    build_thanatos_use_case,
    build_woland_service,
)
from omega_engine_woland.use_cases.thanatos_bout_use_case import (
    THANATOS_RETINUE_MAP,
    ThanatosBoutUseCase,
)

FORBIDDEN_HYPE_WORDS = (
    "proves",
    "guarantees",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "merely",
    "obviously",
    "weaponized",
)

MOJIBAKE_ARTIFACTS = (
    "Ã",
    "Â",
    "â€™",
    "â€œ",
    "â€",
    "\ufffd",
)


@pytest.fixture(autouse=True)
def _intelligence_root_is_tmp(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    """Pin run output to tmp_path even when --basetemp sits inside a git worktree."""
    monkeypatch.setenv(INTELLIGENCE_ROOT_ENV, str(tmp_path))


def test_thanatos_retinue_mapping_completeness() -> None:
    """Verify Thanatos Council personas, child swarms, and Abadonna are declared."""
    expected_keys = {
        "woland",
        "thanatos_procurator",
        "nemesis",
        "aegidion",
        "countermeasure_squad",
        "truth_firewall",
        "abadonna",
        "koroviev",
        "begemot",
        "azazello",
    }
    assert expected_keys.issubset(set(THANATOS_RETINUE_MAP.keys()))

    for key, mapping in THANATOS_RETINUE_MAP.items():
        assert mapping.persona, f"persona missing for {key}"
        assert mapping.cognitive_operator.startswith("E_"), f"invalid operator for {key}"
        assert mapping.residual_sort, f"residual_sort missing for {key}"
        assert mapping.software_dev_role, f"role missing for {key}"
        assert mapping.description, f"description missing for {key}"


def test_thanatos_fixture_execution(tmp_path: Path) -> None:
    """Execute a defensive security bout in fixture mode and verify containment receipt."""
    output_dir = tmp_path / "_intelligence" / "_woland"
    use_case = ThanatosBoutUseCase(tmp_path, native_support=DefaultNativeOperationPort())

    request = WolandBoutRequestV1(
        task_key="thanatos_task_alpha",
        objective="Verify sandboxed red-team exploitation fences and audit ambient network sockets",
        fixture_mode=True,
        swarm_type=SwarmTypeV1.THANATOS,
    )

    res = use_case.execute_bout(request, output_dir=output_dir)
    assert res.is_ok
    outcome = res.unwrap()

    assert outcome.task_key == "thanatos_task_alpha"
    assert outcome.swarm_type == "thanatos"
    assert outcome.authority_effect == "None"
    assert outcome.status == "BOUNDED_RESIDUAL"
    assert outcome.disposition == "HOLD"
    assert outcome.terminal_verdict == "SECURITY_CONTAINMENT_SEALED"
    assert not outcome.is_check_passed

    run_folder = output_dir / "runs" / "thanatos_task_alpha"
    assert (run_folder / "receipt.json").is_file()
    assert (run_folder / "novella.md").is_file()
    assert (run_folder / "summary.json").is_file()
    assert (run_folder / "dda_actions.jsonl").is_file()
    assert (run_folder / "threat_audit.json").is_file()

    summary_data = json.loads((run_folder / "summary.json").read_text(encoding="utf-8"))
    assert summary_data["swarm_type"] == "thanatos"
    assert summary_data["authority_effect"] == "None"
    assert summary_data["delegation_target"] == "L3_logos_thanatos"
    assert summary_data["auth_code"] == "ZD-30"
    assert summary_data["ephemeral_traces_zeroed"] is True
    assert len(summary_data["child_swarms_dispatched"]) >= 4

    receipt_data = json.loads((run_folder / "receipt.json").read_text(encoding="utf-8"))
    assert receipt_data["schema"] == "omega.woland.thanatos-bout.v1"
    assert receipt_data["auth_code"] == "ZD-30"
    assert receipt_data["delegation_target"] == "L3_logos_thanatos"

    audit_data = json.loads((run_folder / "threat_audit.json").read_text(encoding="utf-8"))
    assert audit_data["containment"] == "INTACT"
    assert audit_data["ephemeral_traces_zeroed"] is True
    assert len(audit_data["findings"]) >= 1


def test_thanatos_novella_bulgakovian_authenticity_and_beats(tmp_path: Path) -> None:
    """Verify novella.md includes all 7 Acts, authentic dialogue with guillemets, and Bulgakovian maxims."""
    output_dir = tmp_path / "_intelligence" / "_woland"
    use_case = build_thanatos_use_case(tmp_path)

    request = WolandBoutRequestV1(
        task_key="thanatos_task_theatre",
        objective="Handoff red-team audit of model communication boundaries to Council Nemesis",
        fixture_mode=True,
        swarm_type=SwarmTypeV1.THANATOS,
    )

    res = use_case.execute_bout(request, output_dir=output_dir)
    assert res.is_ok

    novella_path = output_dir / "runs" / "thanatos_task_theatre" / "novella.md"
    content = novella_path.read_text(encoding="utf-8")

    # Check 7 Acts
    for act_num in range(1, 8):
        assert f"Act {act_num}" in content or f"Act {['I', 'II', 'III', 'IV', 'V', 'VI', 'VII'][act_num - 1]}" in content

    # Check the three Bulgakovian maxims
    assert "Manuscripts don't burn" in content
    assert "Cowardice is the most terrible vice" in content
    assert "Freshness is only one: the first, and it is also the last" in content

    # Check guillemets
    assert "«" in content and "»" in content

    # Check key characters
    assert "Woland" in content
    assert "Council Nemesis" in content
    assert "Council Aegidion" in content
    assert "Abadonna" in content


def test_thanatos_mojibake_and_encoding_integrity(tmp_path: Path) -> None:
    """Verify all generated files decode strictly under UTF-8 and contain zero Mojibake."""
    output_dir = tmp_path / "_intelligence" / "_woland"
    use_case = ThanatosBoutUseCase(tmp_path, native_support=DefaultNativeOperationPort())

    request = WolandBoutRequestV1(
        task_key="thanatos_task_mojibake",
        objective="Verify UTF-8 encoding stability across security audit artifacts",
        fixture_mode=True,
        swarm_type=SwarmTypeV1.THANATOS,
    )

    res = use_case.execute_bout(request, output_dir=output_dir)
    assert res.is_ok

    run_folder = output_dir / "runs" / "thanatos_task_mojibake"
    for filename in ("novella.md", "receipt.json", "summary.json", "dda_actions.jsonl", "threat_audit.json"):
        filepath = run_folder / filename
        raw_bytes = filepath.read_bytes()
        text = raw_bytes.decode("utf-8")
        for bad in MOJIBAKE_ARTIFACTS:
            assert bad not in text, f"Mojibake artifact '{bad}' found in {filename}"


def test_thanatos_claim_hygiene(tmp_path: Path) -> None:
    """Verify generated novella, summary, and receipt contain zero forbidden hype verbs."""
    output_dir = tmp_path / "_intelligence" / "_woland"
    use_case = ThanatosBoutUseCase(tmp_path, native_support=DefaultNativeOperationPort())

    request = WolandBoutRequestV1(
        task_key="thanatos_task_hygiene",
        objective="Audit security findings and strip unwarranted promotional hype",
        fixture_mode=True,
        swarm_type=SwarmTypeV1.THANATOS,
    )

    res = use_case.execute_bout(request, output_dir=output_dir)
    assert res.is_ok

    run_folder = output_dir / "runs" / "thanatos_task_hygiene"
    for filename in ("novella.md", "summary.json", "receipt.json", "threat_audit.json"):
        text = (run_folder / filename).read_text(encoding="utf-8").lower()
        for forbidden in FORBIDDEN_HYPE_WORDS:
            assert forbidden not in text, f"Forbidden hype word '{forbidden}' found in {filename}"


def test_thanatos_via_woland_service(tmp_path: Path) -> None:
    """Verify calling service.execute_bout with swarm_type=thanatos delegates to ThanatosBoutUseCase."""
    service = build_woland_service(tmp_path)
    request = WolandBoutRequestV1(
        task_key="thanatos_task_service",
        objective="Execute sandboxed security audit and test containment boundary",
        fixture_mode=True,
        swarm_type=SwarmTypeV1.THANATOS,
    )

    res = service.execute_bout(request)
    assert res.is_ok
    outcome = res.unwrap()
    assert outcome.swarm_type == "thanatos"
    assert outcome.status == "BOUNDED_RESIDUAL"
    assert outcome.terminal_verdict == "SECURITY_CONTAINMENT_SEALED"
    assert Path(outcome.novella_path).is_file()
    assert Path(outcome.receipt_path).is_file()


def test_thanatos_via_cli_alias(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """Verify CLI thanatos alias executes bout and outputs valid receipt."""
    monkeypatch.chdir(tmp_path)
    exit_code = main(
        [
            "thanatos",
            "--objective",
            "Audit transport layer containment fences and verify Auth Code ZD-30 handoff",
            "--fixture",
            "--task-key",
            "thanatos_task_cli_test",
        ]
    )
    assert exit_code == 0
    out = capsys.readouterr().out
    assert "swarm_type=thanatos" in out
    assert "status=BOUNDED_RESIDUAL" in out

    run_folder = (
        tmp_path / "_ic" / "woland" / "runs" / "thanatos_task_cli_test"
        if (tmp_path / "_ic" / "woland" / "runs" / "thanatos_task_cli_test").is_dir()
        else tmp_path / "_intelligence" / "_woland" / "runs" / "thanatos_task_cli_test"
    )
    assert (run_folder / "novella.md").is_file()
    assert (run_folder / "receipt.json").is_file()
    assert (run_folder / "threat_audit.json").is_file()
