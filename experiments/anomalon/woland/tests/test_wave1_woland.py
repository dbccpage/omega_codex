"""Wave 1 Topic 1 (woland) verification tests.

Zero mocks. AuthorityEffect: None.
"""

from __future__ import annotations

import importlib.util
import pathlib
import sys
from fractions import Fraction

import pytest
import yaml
from pydantic import ValidationError

WOLAND_DIR = pathlib.Path(__file__).resolve().parents[1]
REPO_ROOT = WOLAND_DIR.parents[2]
MANIFEST_PATH = WOLAND_DIR / "DECOMPOSITION_MANIFEST.yaml"
CONTRACTS_PATH = WOLAND_DIR / "contracts.py"


def _load_contracts():
    spec = importlib.util.spec_from_file_location("woland_wave1_contracts", CONTRACTS_PATH)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


contracts = _load_contracts()


def _disk_file_count(rel_path: str) -> int:
    target = REPO_ROOT / rel_path
    if not target.exists():
        return 0
    if target.is_file():
        return 1
    return sum(
        1
        for item in target.rglob("*")
        if item.is_file() and "__pycache__" not in item.parts and item.suffix != ".pyc"
    )


def _disk_byte_count(rel_path: str) -> int:
    target = REPO_ROOT / rel_path
    return sum(
        item.stat().st_size
        for item in target.rglob("*")
        if item.is_file() and "__pycache__" not in item.parts and item.suffix != ".pyc"
    )


def test_decomposition_manifest_schema_and_exact_disk_counts() -> None:
    manifest = yaml.safe_load(MANIFEST_PATH.read_text(encoding="utf-8"))
    assert manifest["schema_version"] == "moscow.wave1_decomposition_manifest.v1"
    assert manifest["topic"] == "woland"
    assert manifest["tier"] == "tier1"
    assert manifest["authority_effect"] == "None"
    assert isinstance(manifest["terms"]["holds_on"], str) and manifest["terms"]["holds_on"]
    assert isinstance(manifest["terms"]["supplies_terms"], str) and manifest["terms"]["supplies_terms"]

    expected_pfp_paths = [
        "experiments/pfp/ops/adversary",
        "experiments/pfp/code/rust/core_adversary",
        "experiments/pfp/docs/02_REVIEW_NOTES_WOLAND_AND_RUST_RUNTIME.md",
        "experiments/pfp/docs/08_WOLAND_INTEGRATION_ARCHITECTURE.md",
        "experiments/pfp/docs/governance/rust_ownership_ruling_2026-11-16.md",
    ]
    assert [entry["path"] for entry in manifest["owned_pfp_paths"]] == expected_pfp_paths

    expected_woland_paths = [
        "experiments/woland/00_INDEX.md",
        "experiments/woland/01_WOLAND_PYTHON_CORE_AND_SWARM.md",
        "experiments/woland/02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md",
        "experiments/woland/03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md",
        "experiments/woland/04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md",
        "experiments/woland/05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md",
        "experiments/woland/90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md",
        "experiments/woland/FILE_COVERAGE_LEDGER.md",
        "experiments/woland/design/00_DESIGN_INDEX.md",
        "experiments/woland/design/04_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md",
        "experiments/woland/design/05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md",
        "experiments/woland/design/P0_SHARED_SPINE_LOCK.md",
        "experiments/woland/design/P4_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md",
        "experiments/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md",
        "experiments/woland/_archive",
    ]
    assert [entry["path"] for entry in manifest["owned_woland_paths"]] == expected_woland_paths

    archive_entries = [
        entry
        for entry in manifest["owned_woland_paths"]
        if entry["path"] == "experiments/woland/_archive"
    ]
    assert len(archive_entries) == 1
    assert archive_entries[0]["disposition"] == "QUARANTINE_ARCHIVE"
    assert archive_entries[0]["byte_count"] == _disk_byte_count("experiments/woland/_archive")

    for section in (
        "owned_pfp_paths",
        "owned_woland_paths",
        "world_b_rust_owners",
        "world_c_rust_references",
    ):
        for entry in manifest[section]:
            actual_count = _disk_file_count(entry["path"])
            assert actual_count == entry["file_count"], (entry["path"], actual_count)
            if entry["on_disk"]:
                assert (REPO_ROOT / entry["path"]).exists(), entry["path"]
            else:
                assert not (REPO_ROOT / entry["path"]).exists(), entry["path"]
                resolved = entry["resolved_disk_path"]
                assert (REPO_ROOT / resolved).exists(), resolved
                assert _disk_file_count(resolved) == entry["resolved_file_count"]

    for ref_entry in manifest["world_c_rust_references"]:
        assert ref_entry["status"] == "[UNCOMPILED_UNVERIFIED]"

    for dep in manifest["read_only_dependencies"]:
        assert (REPO_ROOT / dep["path"]).exists(), dep["path"]

    decision_ids = {item["id"] for item in manifest["open_decisions"]}
    assert decision_ids == {"W-01", "W-02", "W-03", "W-04", "W-05", "WOL-DEC-01", "WOL-DEC-02"}

    neg_ids = {item["id"] for item in manifest["negative_controls_retained"]}
    assert neg_ids == {"R2-R4", "WF52", "WF53"}


def test_woland_bout_request_happy_path_and_refusals() -> None:
    req = contracts.WolandBoutRequestV1(
        objective="Inspect seam invariants for woland Wave 1",
        task_key="woland.wave1.check-01",
        carrier_context={
            "subject_path": "experiments/anomalon/woland/contracts.py",
            "subject_kind": "python_module",
            "bout_id": "bout-001",
            "findings": [{"code": "NONE", "severity": "INFO"}],
            "antibodies": [],
            "evidence_receipt": "sha256:" + "0" * 64,
        },
        fixture_mode=True,
        max_rounds=2,
        terms_ref="terms:moscow.woland.wave1.v1",
    )
    assert req.authority_effect == "None"
    assert req.fixture_mode is True
    assert req.max_rounds == 2

    with pytest.raises(ValidationError):
        contracts.WolandBoutRequestV1(
            objective="Test extra field",
            task_key="woland.extra",
            terms_ref="terms:test",
            unexpected_field="nope",
        )

    with pytest.raises(ValidationError):
        contracts.WolandBoutRequestV1(
            objective="Test non-allowlisted carrier key",
            task_key="woland.bad_carrier",
            carrier_context={"arbitrary_key": "value"},
            terms_ref="terms:test",
        )

    with pytest.raises(ValidationError):
        contracts.WolandBoutRequestV1(
            objective="Test nested secret key",
            task_key="woland.nested_secret",
            carrier_context={"findings": [{"api_key": "value"}]},
            terms_ref="terms:test",
        )

    with pytest.raises(ValidationError):
        contracts.WolandBoutRequestV1(
            objective="Test nested expected leak key",
            task_key="woland.nested_expected",
            carrier_context={"evidence_receipt": {"expected": "42"}},
            terms_ref="terms:test",
        )

    with pytest.raises(ValidationError):
        contracts.WolandBoutRequestV1(
            objective="Test nested secret value",
            task_key="woland.secret_value",
            carrier_context={"subject_path": "sk-1234567890abcdef"},
            terms_ref="terms:test",
        )

    with pytest.raises(ValidationError):
        contracts.WolandBoutRequestV1(
            objective="Test float in carrier",
            task_key="woland.float_carrier",
            carrier_context={"findings": [{"score": 0.1}]},
            terms_ref="terms:test",
        )

    with pytest.raises(ValidationError):
        contracts.WolandBoutRequestV1(
            objective="Test bool max_rounds",
            task_key="woland.bool_rounds",
            max_rounds=True,
            terms_ref="terms:test",
        )

    with pytest.raises(ValidationError):
        contracts.WolandBoutRequestV1(
            objective="Test zero max_rounds",
            task_key="woland.zero_rounds",
            max_rounds=0,
            terms_ref="terms:test",
        )

    with pytest.raises(ValidationError):
        contracts.WolandBoutRequestV1(
            objective="Test non-None authority_effect",
            task_key="woland.auth",
            terms_ref="terms:test",
            authority_effect="Promote",
        )


def test_budget_ledger_pre_dispatch_refused_vs_post_dispatch_unknown() -> None:
    ledger = contracts.SplitPhaseBudgetLedger(limit_microusd=1_000)

    ledger.reserve("att-pre-01", 400)
    assert ledger.available_microusd == 600
    pre_settlement = contracts.BudgetLedgerSettlement.pre_dispatch_refusal(
        attempt_id="att-pre-01",
        reserved_microusd=400,
        reason_code="HOST_BINARY_NOT_FOUND",
    )
    ledger.settle(pre_settlement)
    assert pre_settlement.phase is contracts.BudgetLedgerPhaseV1.PRE_DISPATCH_REFUSED
    assert pre_settlement.charged_microusd == 0
    assert pre_settlement.refunded_microusd == 400
    assert pre_settlement.auto_refund_suppressed is False
    assert pre_settlement.model_calls_delta == 0
    assert pre_settlement.preflight_refusals_delta == 1
    assert ledger.spent_microusd == 0
    assert ledger.available_microusd == 1_000
    assert ledger.model_calls == 0
    assert ledger.preflight_refusals == 1

    ledger.reserve("att-post-02", 350)
    assert ledger.available_microusd == 650
    post_settlement = contracts.BudgetLedgerSettlement.post_dispatch_unknown(
        attempt_id="att-post-02",
        reserved_microusd=350,
        reason_code="PROVIDER_TRANSPORT_TIMEOUT",
    )
    ledger.settle(post_settlement)
    assert post_settlement.phase is contracts.BudgetLedgerPhaseV1.POST_DISPATCH_UNKNOWN
    assert post_settlement.charged_microusd == 350
    assert post_settlement.refunded_microusd == 0
    assert post_settlement.auto_refund_suppressed is True
    assert post_settlement.model_calls_delta == 1
    assert post_settlement.preflight_refusals_delta == 0
    assert ledger.spent_microusd == 350
    assert ledger.available_microusd == 650
    assert ledger.model_calls == 1
    assert ledger.preflight_refusals == 1

    with pytest.raises(ValidationError):
        contracts.BudgetLedgerSettlement(
            attempt_id="bad-pre",
            phase=contracts.BudgetLedgerPhaseV1.PRE_DISPATCH_REFUSED,
            reserved_microusd=100,
            charged_microusd=100,
            refunded_microusd=0,
            auto_refund_suppressed=False,
            model_calls_delta=0,
            preflight_refusals_delta=1,
            reason_code="BAD",
        )

    with pytest.raises(ValidationError):
        contracts.BudgetLedgerSettlement(
            attempt_id="bad-post",
            phase=contracts.BudgetLedgerPhaseV1.POST_DISPATCH_UNKNOWN,
            reserved_microusd=100,
            charged_microusd=0,
            refunded_microusd=100,
            auto_refund_suppressed=False,
            model_calls_delta=1,
            preflight_refusals_delta=0,
            reason_code="BAD",
        )


def test_swarm_specialization_narrowing_and_wol_decisions() -> None:
    base = contracts.WOLAND_BASE_SPECIALIZATION_V1
    assert len(base.licensed_ports) == 11
    assert len(base.routing_terminals) == 7

    narrowed = contracts.specialize(
        base,
        specialization_id="woland.research_narrow",
        extra_skills=("/research-paper",),
        licensed_ports=frozenset(
            {
                contracts.PortName.WOLAND_RUNTIME,
                contracts.PortName.NATIVE_BOUT,
                contracts.PortName.ENVELOPE_STORE,
            }
        ),
        routing_terminals=frozenset(
            {contracts.RoutingTerminal.CHECK_PASSED, contracts.RoutingTerminal.REFUSED}
        ),
        budget=contracts.BudgetDefaultsV1(max_rounds=2, compute_budget=50, max_cost_microusd=0),
    )
    narrowed.validate_within(base)

    with pytest.raises(contracts.SpecializationError, match="PORT_WIDENING"):
        contracts.specialize(
            narrowed,
            specialization_id="woland.widened_port",
            licensed_ports=frozenset(
                {
                    contracts.PortName.WOLAND_RUNTIME,
                    contracts.PortName.NATIVE_BOUT,
                    contracts.PortName.SEAT_TRANSPORT,
                }
            ),
        )

    with pytest.raises(contracts.SpecializationError, match="TERMINAL_WIDENING"):
        contracts.specialize(
            narrowed,
            specialization_id="woland.widened_terminal",
            routing_terminals=frozenset(
                {
                    contracts.RoutingTerminal.CHECK_PASSED,
                    contracts.RoutingTerminal.REFUSED,
                    contracts.RoutingTerminal.REPAIR,
                }
            ),
        )

    with pytest.raises(contracts.SpecializationError, match="BUDGET_WIDENING"):
        contracts.specialize(
            narrowed,
            specialization_id="woland.widened_budget",
            budget=contracts.BudgetDefaultsV1(
                max_rounds=2, compute_budget=50, max_cost_microusd=100
            ),
        )

    unparented = contracts.SwarmSpecializationV1(
        specialization_id="woland.rogue",
        ancestry=(contracts.WOLAND_ANCESTOR, "woland.rogue"),
        required_skills=(contracts.WOLAND_SKILL,),
        licensed_ports=frozenset({contracts.PortName.WOLAND_RUNTIME}),
        stage_plan=(
            contracts.StageBindingV1(
                stage_id="intake", act="I", ports=(contracts.PortName.WOLAND_RUNTIME,)
            ),
        ),
        routing_terminals=frozenset({contracts.RoutingTerminal.REFUSED}),
        budget=contracts.BudgetDefaultsV1(max_rounds=1, compute_budget=10, max_cost_microusd=0),
    )
    with pytest.raises(contracts.SpecializationError, match="ANCESTRY_WIDENING"):
        unparented.validate_within(narrowed)

    dec_ids = {d.decision_id for d in contracts.WOL_DECISIONS}
    assert dec_ids == {"WOL-DEC-01", "WOL-DEC-02"}
    for dec in contracts.WOL_DECISIONS:
        assert isinstance(dec, contracts.WolDecisionRecordV1)
        assert dec.authority_effect == "None"
        assert dec.default_recommendation in dec.options


def test_rq_wol_01_through_04_invariants() -> None:
    # RQ-WOL-01: World A Adversary specialization ports & terminals parity
    ops_root = str(REPO_ROOT / "experiments" / "pfp" / "ops")
    pfp_root = str(REPO_ROOT / "experiments" / "pfp")
    for p in (ops_root, pfp_root):
        if p not in sys.path:
            sys.path.insert(0, p)

    from adversary.domain.specialization import (
        ADVERSARY_BASE_SPECIALIZATION_V1,
        PortName as AdversaryPortName,
        ROUTING_TERMINALS as ADVERSARY_ROUTING_TERMINALS,
    )

    assert len(list(AdversaryPortName)) == len(list(contracts.PortName)) == 11
    assert len(ADVERSARY_ROUTING_TERMINALS) == len(list(contracts.RoutingTerminal)) == 7
    assert {t.value for t in contracts.RoutingTerminal} == ADVERSARY_ROUTING_TERMINALS
    assert len(ADVERSARY_BASE_SPECIALIZATION_V1.stage_plan) == 7

    # RQ-WOL-02: Float-refusing canonical JSON (OBS-02)
    encoded = contracts.canonical_json_dumps({"b": 2, "a": [1, True, "ok"]})
    assert encoded == '{"a":[1,true,"ok"],"b":2}'
    with pytest.raises(ValueError, match="CANONICAL_JSON_FLOAT_REFUSED"):
        contracts.canonical_json_dumps({"value": 0.1})
    with pytest.raises(ValueError, match="CANONICAL_JSON_TYPE_REFUSED"):
        contracts.canonical_json_dumps({"obj": object()})

    # RQ-WOL-03: 36 gate YAMLs exist in experiments/pfp/pfp/infrastructure/yaml/gates/
    gates_root = REPO_ROOT / "experiments" / "pfp" / "pfp" / "infrastructure" / "yaml" / "gates"
    yaml_files = [p for p in gates_root.rglob("*.yaml") if p.is_file()]
    assert len(yaml_files) == 36
    assert contracts.WOL_DEC_01.decision_id == "WOL-DEC-01"

    # RQ-WOL-04: Sequential scheduler intergate bounds (max_parallelism == 1, hysteresis [0.8, 1.2], KL [0.15, 3.5])
    for stack_name, stage_count in (
        ("WF_RESEARCH_PFP", 7),
        ("OEARS", 8),
        ("Teamwork", 11),
        ("Teamwork", 12),
    ):
        env = contracts.SchedulerIntergateEnvelopeV1(
            stack_name=stack_name,
            stage_count=stage_count,
            max_parallelism=1,
            flow_hysteresis=Fraction(1, 1),
            kl_surprise=Fraction(1, 2),
        )
        assert env.max_parallelism == 1

    with pytest.raises(ValidationError):
        contracts.SchedulerIntergateEnvelopeV1(
            stack_name="WF_RESEARCH_PFP",
            stage_count=7,
            max_parallelism=2,
            flow_hysteresis=Fraction(1, 1),
            kl_surprise=Fraction(1, 2),
        )

    with pytest.raises(ValidationError, match="FLOW_HYSTERESIS_OUT_OF_BAND"):
        contracts.SchedulerIntergateEnvelopeV1(
            stack_name="OEARS",
            stage_count=8,
            max_parallelism=1,
            flow_hysteresis=Fraction(3, 2),
            kl_surprise=Fraction(1, 2),
        )

    with pytest.raises(ValidationError, match="KL_SURPRISE_OUT_OF_BAND"):
        contracts.SchedulerIntergateEnvelopeV1(
            stack_name="Teamwork",
            stage_count=12,
            max_parallelism=1,
            flow_hysteresis=Fraction(1, 1),
            kl_surprise=Fraction(4, 1),
        )
