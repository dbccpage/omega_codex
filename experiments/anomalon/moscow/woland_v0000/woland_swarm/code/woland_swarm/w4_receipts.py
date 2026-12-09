"""Exact receipts for the W4 scheduler, binary, OS seam, and UID questions.

AuthorityEffect: None.
authorized_by: None.

The functions call the shipped adversary scheduler and intergate evaluator.
They do not add code/rust/anomalon as a workspace member and they do not
rewrite a stage count when an interval is not preserved.
"""

from __future__ import annotations

import json
import tomllib
from fractions import Fraction
from pathlib import Path
from typing import Any

FLOW_LOW = Fraction("0.8")
FLOW_HIGH = Fraction("1.2")
KL_LOW = Fraction("0.15")
KL_HIGH = Fraction("3.5")
_DIGEST = "sha256:" + ("ab" * 32)
_LICENSE = "sha256:" + ("cd" * 32)


def repo_root() -> Path:
    """Resolve the omega_codex repository root dynamically."""
    here = Path(__file__).resolve()
    for candidate in here.parents:
        if (candidate / "code" / "rust" / "Cargo.toml").is_file():
            return candidate
    raise RuntimeError(f"cannot locate omega_codex root above {here}")


def _ensure_ops(root: Path) -> None:
    import sys

    ops = root / "experiments" / "pfp" / "ops"
    pfp = root / "experiments" / "pfp"
    for path in (pfp, ops):
        text = str(path)
        if text not in sys.path:
            sys.path.append(text)


def stack_census() -> dict[str, tuple[str, ...]]:
    """Stage labels imported from the three named stacks."""
    _ensure_ops(repo_root())
    from adversary.domain.research.stage_spec import (
        CODE_STAGE_PIPELINE,
        RIP_PAPERS_STAGE_PIPELINE,
    )
    from adversary.domain.specialization import ACTS
    from adversary.use_cases.researcher.researcher_swarm import PACKET_IDS
    from adversary.use_cases.teamwork import PANEL_ROLE_ORDER

    return {
        "wf_research_pfp_acts": tuple(ACTS),
        "wf_research_pfp_packets": tuple(PACKET_IDS[stage] for stage in sorted(PACKET_IDS)),
        "oears_rip_papers": tuple(stage.stage_id for stage in RIP_PAPERS_STAGE_PIPELINE),
        "oears_code": tuple(stage.stage_id for stage in CODE_STAGE_PIPELINE),
        "teamwork_panel": tuple(PANEL_ROLE_ORDER),
    }


def _scheduler_class():
    """Load DeterministicSchedulerV1.

    ``adversary.stage.application`` installs a DDC alphabet from
    ``code/rust/core_operad_canon/src/lib.rs`` at import. That file is absent
    here, and the scheduler module does not read it, so the class is loaded
    from ``scheduler.py`` without running that installer.
    """
    import importlib
    import sys
    import types

    alphabet = repo_root() / "code/rust/core_operad_canon/src/lib.rs"
    module_name = "adversary.stage.application.scheduler"
    if alphabet.is_file():
        module = importlib.import_module(module_name)
        return module.DeterministicSchedulerV1, True
    package_name = "adversary.stage.application"
    if package_name not in sys.modules:
        import adversary.stage  # noqa: F401  (parent package)

        package = types.ModuleType(package_name)
        package.__path__ = [
            str(repo_root() / "experiments/pfp/ops/adversary/stage/application")
        ]
        package.__package__ = package_name
        sys.modules[package_name] = package
    module = importlib.import_module(module_name)
    return module.DeterministicSchedulerV1, False


def _linear_scheduler(name: str, labels: tuple[str, ...], *, max_parallelism: int = 1):
    DeterministicSchedulerV1, _alphabet_present = _scheduler_class()
    from adversary.stage.domain.evaluation import StopConditionV1
    from adversary.stage.domain.packets import LicensedWorkflowPlanV1
    from adversary.stage.domain.topology import (
        NodeAssignmentV1,
        SceneGraphV1,
        SceneSpecV1,
        SceneTransitionV1,
        SeatRequirementV1,
        SwarmDefinitionV1,
        SwarmProfileV1,
    )

    if len(labels) < 2 or len(set(labels)) != len(labels):
        raise ValueError(f"{name} needs distinct labels")
    scenes = tuple(
        sorted(
            (
                SceneSpecV1(
                    scene_id=label,
                    purpose=f"{name} stage",
                    required_seat_ids=("seat",),
                    allowed_result_statuses=("PASS",),
                    max_visits=1,
                    terminal=(label == labels[-1]),
                )
                for label in labels
            ),
            key=lambda scene: scene.scene_id,
        )
    )
    transitions = tuple(
        sorted(
            (
                SceneTransitionV1(
                    transition_id=f"step-{index:02d}",
                    source_scene_id=labels[index],
                    target_scene_id=labels[index + 1],
                    trigger_statuses=("PASS",),
                    residual_codes=(),
                    priority=index,
                )
                for index in range(len(labels) - 1)
            ),
            key=lambda edge: (edge.priority, edge.transition_id),
        )
    )
    graph = SceneGraphV1(entry_scene_id=labels[0], scenes=scenes, transitions=transitions)
    definition = SwarmDefinitionV1(
        definition_name=f"{name}-n1",
        seat_requirements=(
            SeatRequirementV1(
                seat_id="seat",
                trust_domain="PRODUCER",
                required_operations=("observe",),
                required_colours=("witness",),
            ),
        ),
        skill_catalog_id=_DIGEST,
        max_parallelism=max_parallelism,
    )
    profile = SwarmProfileV1(
        profile_name=f"{name}-profile",
        base_definition_id=definition.definition_id,
        scene_graph_id=graph.graph_id,
        skill_ids=("observe",),
    )
    plan = LicensedWorkflowPlanV1(
        plan_name=f"{name}-plan",
        catalog_id=_DIGEST,
        assignments=tuple(
            NodeAssignmentV1(
                scene_id=label,
                seat_id="seat",
                agent_id="agent-a",
                operation_ids=("observe",),
                agent_license_id=_LICENSE,
            )
            for label in labels
        ),
        normalized_operation_ids=("observe",),
    )
    stop = StopConditionV1(
        max_scene_steps=len(labels) + 2,
        max_dry_rounds=2,
        max_total_budget=len(labels) + 2,
    )
    return DeterministicSchedulerV1(definition, profile, graph, plan, stop)


def replay_stack(name: str, labels: tuple[str, ...]) -> dict[str, Any]:
    """Replay one stack at max_parallelism 1 and keep its own length."""
    from adversary.stage.domain.evaluation import ProgressMeasureV1
    from adversary.stage.domain.packets import AgentResultV1, WorkPacketV1

    scheduler = _linear_scheduler(name, labels)
    if scheduler.definition.max_parallelism != 1:
        raise RuntimeError("scheduler was not constructed at N=1")
    packet = WorkPacketV1(
        task_key=f"{name}-task",
        scene_id=labels[0],
        objective=f"replay {name}",
        input_artifact_refs=(),
        acceptance_criteria=("stage-advanced",),
        budget_units=len(labels) + 2,
        evaluator_epoch_id=_DIGEST,
    )
    progress = ProgressMeasureV1(changed_state=1)
    results = tuple(
        AgentResultV1(
            agent_id="agent-a",
            trust_domain="PRODUCER",
            scene_id=label,
            work_packet_id=packet.packet_id,
            status="PASS",
        )
        for label in labels[:-1]
    )
    state = scheduler.replay(f"{name}-run", packet, results, tuple(progress for _ in results))
    return {
        "name": name,
        "stage_count": len(labels),
        "labels": list(labels),
        "max_parallelism": scheduler.definition.max_parallelism,
        "terminal_status": state.terminal_status,
        "final_scene_id": state.current_scene_id,
        "scene_steps": state.scene_steps,
    }


def _refuses_parallelism_above_one() -> str:
    try:
        _linear_scheduler("parallel-probe", ("s00", "s01"), max_parallelism=2)
    except ValueError as exc:
        return str(exc)
    return ""


def interval_verdict() -> dict[str, Any]:
    """Ask the shipped evaluator whether both intervals hold."""
    from adversary.domain.intergates import IntergateEvaluator
    from adversary.domain.intergates.payload_contract import SOURCE_CONTRACT_PROFILE

    evaluator = IntergateEvaluator()
    flow_low = evaluator.evaluate_transition(
        "PFP-IG-01-FLOW-BAND",
        {"prompt_complexity_delta": FLOW_LOW, "agent_capacity_score": 1},
    )
    flow_high = evaluator.evaluate_transition(
        "PFP-IG-01-FLOW-BAND",
        {"prompt_complexity_delta": FLOW_HIGH, "agent_capacity_score": 1},
    )
    flow_under = evaluator.evaluate_transition(
        "PFP-IG-01-FLOW-BAND",
        {"prompt_complexity_delta": Fraction(79, 100), "agent_capacity_score": 1},
    )
    admitted_tenth = Fraction(1, 10)
    legacy = evaluator.evaluate_transition(
        "PFP-IG-02-EPISTEMIC-SURPRISE",
        {"epistemic_entropy_delta": admitted_tenth, "gauge_shift_applied": False},
    )
    source = evaluator.evaluate_transition(
        "PFP-IG-02-EPISTEMIC-SURPRISE",
        {
            "contract_profile": SOURCE_CONTRACT_PROFILE,
            "round_number": 1,
            "previous_prompt_kl_divergence": admitted_tenth,
            "carrier_isomorphism_valid": True,
            "carrier_mapping": {},
        },
    )
    flow_holds = (
        flow_low.status == "PASS"
        and flow_high.status == "PASS"
        and flow_under.refusal_code == "FLOW_STAGNATION_DETECTED"
        and FLOW_LOW == Fraction(4, 5)
        and FLOW_HIGH == Fraction(6, 5)
    )
    kl_holds = (
        source.refusal_code is None
        and KL_LOW <= admitted_tenth <= KL_HIGH
    )
    return {
        "flow_interval_holds": flow_holds,
        "flow_low_status": flow_low.status,
        "flow_high_status": flow_high.status,
        "flow_under_code": flow_under.refusal_code,
        "kl_interval_holds": kl_holds,
        "legacy_surprise_status": legacy.status,
        "legacy_admits_one_tenth": legacy.status == "PASS",
        "one_tenth_below_kl_low": admitted_tenth < KL_LOW,
        "kl_low": str(KL_LOW),
        "kl_high": str(KL_HIGH),
        "source_profile_code": source.refusal_code,
    }


def scheduler_receipt() -> dict[str, Any]:
    """Replay each disk stack at N=1. Do not merge counts when KL breaks."""
    _ensure_ops(repo_root())
    census = stack_census()
    replays = [replay_stack(name, labels) for name, labels in census.items()]
    intervals = interval_verdict()
    counts = {item["name"]: item["stage_count"] for item in replays}
    distinct = len(set(counts.values())) == len(counts)
    kl_holds = bool(intervals["kl_interval_holds"])
    merged = False
    lengths_11_or_12 = sorted(count for count in counts.values() if count in (11, 12))
    return {
        "authority_effect": "None",
        "authorized_by": "None",
        "max_parallelism": 1,
        "parallelism_above_one_refusal": _refuses_parallelism_above_one(),
        "counts": counts,
        "lengths_11_or_12": lengths_11_or_12,
        "replays": replays,
        "intervals": intervals,
        "stage_counts_merged": merged,
        "counts_are_distinct": distinct,
        "merge_refused_because": (
            "kl_interval_does_not_hold" if not kl_holds else "counts_remain_distinct"
        ),
        "ddc_alphabet_source_present": (
            repo_root() / "code/rust/core_operad_canon/src/lib.rs"
        ).is_file(),
    }


def binary_discovery_receipt(root: Path | None = None) -> dict[str, Any]:
    """Compare the sidecar receipt name with the two live binary identities."""
    root = repo_root() if root is None else root
    sandbox_cargo = tomllib.loads(
        (root / "code/rust/protocol/sandbox/Cargo.toml").read_text(encoding="utf-8")
    )
    host_cargo = tomllib.loads(
        (root / "code/rust/runtime/symbol_host_runtime/Cargo.toml").read_text(encoding="utf-8")
    )
    receipt_path = (
        root
        / "experiments/pfp/workflows/wf52_finite_qm_benchmark/native_sidecar_host/build_receipt.json"
    )
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    receipt_name = Path(receipt["binary"]["path"]).name
    sandbox_names = tuple(item["name"] for item in sandbox_cargo.get("bin", []))
    host_names = tuple(item["name"] for item in host_cargo.get("bin", []))
    host_package = host_cargo["package"]["name"]
    same = receipt_name in sandbox_names or receipt_name in host_names or receipt_name == host_package
    return {
        "authority_effect": "None",
        "code": "MATCH" if same else "NATIVE_BINARY_CHANGED",
        "receipt_binary_name": receipt_name,
        "omega_sandbox_bin_names": list(sandbox_names),
        "symbol_host_bin_names": list(host_names),
        "symbol_host_package": host_package,
        "hashes_compared": False,
    }


def _workspace_members(root: Path) -> list[str]:
    cargo = tomllib.loads((root / "code/rust/Cargo.toml").read_text(encoding="utf-8"))
    return list(cargo["workspace"]["members"])


def os_seam_receipt(root: Path | None = None) -> dict[str, Any]:
    """Map the on-disk OS seam onto TaskEnvelopeV1 and the DPAPI CAS notes."""
    root = repo_root() if root is None else root
    _ensure_ops(root)
    import dataclasses

    from operating_system.adapters.security.key_protectors import WindowsDpapiKeyProtector
    from operating_system.domain.task import SCHEMA_TASK_ENVELOPE, TaskEnvelopeV1
    from operating_system.infrastructure.encrypted_artifact_cas import EncryptedArtifactCas

    members = _workspace_members(root)
    anomalon_members = [item for item in members if "anomalon" in item.replace("\\", "/")]
    return {
        "authority_effect": "None",
        "task_envelope_schema": SCHEMA_TASK_ENVELOPE,
        "task_envelope_type": TaskEnvelopeV1.__name__,
        "task_envelope_fields": sorted(field.name for field in dataclasses.fields(TaskEnvelopeV1)),
        "cas_type": EncryptedArtifactCas.__name__,
        "dpapi_protector_id": WindowsDpapiKeyProtector.protector_id,
        "dpapi_fixture_only": WindowsDpapiKeyProtector.fixture_only,
        "anomalon_workspace_members": anomalon_members,
        "world_c_added": bool(anomalon_members),
    }


def _cited_countermeasure_uids(yaml_text: str) -> tuple[str, ...]:
    import re

    return tuple(sorted(set(re.findall(r"defense:[a-z0-9_]+", yaml_text))))


def _rust_text(root: Path) -> tuple[str, str]:
    def collect(folder: Path) -> str:
        parts: list[str] = []
        for path in folder.rglob("*.rs"):
            parts.append(path.read_text(encoding="utf-8", errors="replace"))
        return "\n".join(parts)

    return (
        collect(root / "code/rust/checks"),
        collect(root / "code/rust/cognitive_warfare"),
    )


def uid_parity(pairs: dict[str, str], checks_text: str, cog_text: str) -> dict[str, Any]:
    """Fail when an exploit UID is unbound or a countermeasure UID is absent."""
    dangling: list[str] = []
    unmapped: list[str] = []
    for exploit, counter in pairs.items():
        if not counter:
            unmapped.append(exploit)
            continue
        in_checks = counter in checks_text
        in_cog = counter in cog_text
        exploit_placed = (not exploit) or (exploit in checks_text or exploit in cog_text)
        if not in_checks or not in_cog or not exploit_placed:
            dangling.append(counter if counter else exploit)
    status = "FAIL" if dangling or unmapped else "PASS"
    return {
        "status": status,
        "dangling": sorted(set(dangling)),
        "unmapped": sorted(set(unmapped)),
    }


def uid_parity_receipt(root: Path | None = None) -> dict[str, Any]:
    """Frozen comparison of PFP-IG-09 countermeasure UIDs against the Rust trees."""
    root = repo_root() if root is None else root
    yaml_path = (
        root
        / "experiments/pfp/pfp/infrastructure/yaml/gates/intergates/09_deception_countermeasure_tie.yaml"
    )
    cited = _cited_countermeasure_uids(yaml_path.read_text(encoding="utf-8"))
    checks_text, cog_text = _rust_text(root)
    if not cited:
        verdict = {"status": "FAIL", "dangling": [], "unmapped": ["NO_CITED_UID"]}
    else:
        pairs = {uid: uid for uid in cited}
        verdict = uid_parity(pairs, checks_text, cog_text)
    return {
        "authority_effect": "None",
        "cited_countermeasure_uids": list(cited),
        **verdict,
    }
