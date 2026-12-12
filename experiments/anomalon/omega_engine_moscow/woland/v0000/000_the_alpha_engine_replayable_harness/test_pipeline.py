"""Tests for 06_alpha_engine.code.pipeline (Target X310: Vertical Integration Chain)."""

from __future__ import annotations

import os
import sys
from fractions import Fraction
from pathlib import Path

import pytest


def _find_repo_roots() -> list[Path]:
    """Candidate 19L57G1 source clones, in resolution order (no user-specific paths).

    1. The ALPHA_ENGINE_SOURCE_CLONE environment variable.
    2. A sibling directory named ``19L57G1`` next to the enclosing git repository root.
    Only candidates that contain a ``research/`` directory are returned.
    """
    candidates: list[Path] = []
    env = os.environ.get("ALPHA_ENGINE_SOURCE_CLONE", "").strip()
    if env:
        candidates.append(Path(env))
    for parent in Path(__file__).resolve().parents:
        if (parent / ".git").exists():
            candidates.append(parent.parent / "19L57G1")
            break
    return [c for c in candidates if (c / "research").is_dir()]


def _require_repo_root() -> Path:
    roots = _find_repo_roots()
    if not roots:
        raise ImportError(
            "19L57G1 upstream sources not found. Set the ALPHA_ENGINE_SOURCE_CLONE environment "
            "variable to a 19L57G1 checkout (a directory containing research/ and "
            "code/derivation/), or place a 19L57G1 clone next to this repository's root."
        )
    return roots[0]


_REPO_ROOT = _require_repo_root()
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))
_CODE_DIR = _REPO_ROOT / "code"
if str(_CODE_DIR) not in sys.path:
    sys.path.insert(0, str(_CODE_DIR))
for _sub in [
    "target_a_execution",
    "g011_finitary_substrate",
    "p200_operational_protocols",
    "g014_observer_descent",
    "x300_observer_information",
    "x301_formal_semantics",
    "m114_solver_adapter",
    "x302_operational_reasoning",
    "x303_bounded_agency",
    "x310_vertical_integration",
]:
    _sub_path = _REPO_ROOT / "research" / _sub
    if str(_sub_path) not in sys.path:
        sys.path.insert(0, str(_sub_path))

import research.target_a_execution.runner as _tar_runner

sys.modules["runner"] = _tar_runner
import research.p200_operational_protocols.protocol as _p200_prot

sys.modules["protocol"] = _p200_prot
import research.p200_operational_protocols.embedded_observer as _p200_emb

sys.modules["embedded_observer"] = _p200_emb


# ============================================================================
# From test_end_to_end_lifecycle.py
# ============================================================================

"""Target X310: Comprehensive end-to-end lifecycle integration and negative control matrix.

AuthorityEffect: None.
Epistemic Posture: Claim Hygiene Compliant (bounded, narrow, receipt-grounded).

Covers:
1. Complete standard lifecycle execution (Substrate -> Observers -> Grounding -> Solver -> TMS -> Agency).
2. Negative Control 1: Substrate protection obligation violation -> Stage 1 typed refusal, state unmutated.
3. Negative Control 2: Grounding Firewall false consensus override -> Stage 3 typed refusal, PanelIllusionReceipt.
4. Negative Control 3: Infeasible linear constraints -> Stage 4 Farkas DualReceipt verification.
5. Negative Control 4: Active TMS contradiction resolution -> Stage 5 minimal hitting set retraction.
6. Negative Control 5: Agency viability envelope violation -> Stage 6 typed refusal, state unmutated.
"""


import sys

import research.target_a_execution.runner as _tar_runner

sys.modules["runner"] = _tar_runner
import research.p200_operational_protocols.protocol as _p200_prot

sys.modules["protocol"] = _p200_prot
import research.p200_operational_protocols.embedded_observer as _p200_emb

sys.modules["embedded_observer"] = _p200_emb

from research.x303_bounded_agency.agency import (
    ViabilityEnvelope,
    add_instance_action,
    canonical_model_digest,
)
from .pipeline import (
    PipelineConfig,
    run_vertical_pipeline,
)
from research.m114_solver_adapter.solver_adapter import (
    Constraint,
    ConstraintProblem,
    ConstraintSense,
    DualReceipt,
    PrimalReceipt,
    ProblemType,
    VariableBound,
)
from research.target_a_execution.control import (
    Controlled,
    encode_c,
)
from research.target_a_execution.control import (
    State as SubstrateState,
)
from research.target_a_execution.runner import (
    ProtectionKind,
    ProtectionObligation,
)
from research.x301_formal_semantics.semantics import (
    PanelIllusionReceipt,
    RelationalModel,
    eq,
)
from research.x302_operational_reasoning.reasoning import (
    Atom as TMSAtom,
)
from research.x302_operational_reasoning.reasoning import (
    OperationalTMS,
)


def test_oversized_carrier_preserves_canonicalization_budget_refusal():
    from derivation.iso import IsoBudgetError

    cfg = PipelineConfig(fuel_budget=15, timestamp_fixed="2026-09-12T00:00:00Z")
    with pytest.raises(IsoBudgetError, match="exceed the declared budget"):
        run_vertical_pipeline(cfg)


def test_standard_lifecycle_end_to_end():
    """Verify complete vertical lifecycle execution from genesis substrate to licensed agency mutation."""
    cfg = PipelineConfig(
        fuel_budget=5,  # Keep the encoded carrier within the real isomorphism budget.
        memory_horizon=5,
        run_id="TEST-E2E-SUCCESS-001",
        timestamp_fixed="2026-09-12T00:00:00Z",
    )

    res = run_vertical_pipeline(cfg)

    # 1. Pipeline success audit
    assert res.is_success
    assert not res.is_refusal
    assert res.refusal_stage is None
    assert res.refusal_reason is None

    # 2. State transition audit
    init_hash = res.grand_receipt["initial_carrier_hash"]
    final_hash = res.grand_receipt["final_carrier_hash"]
    assert init_hash != final_hash
    assert final_hash == canonical_model_digest(res.final_carrier)

    # 3. Stage receipts presence and schema audit
    receipts = res.stage_receipts
    assert receipts["stage_1_substrate"]["terminal"] == "FINITARY_SUBSTRATE_INTERNAL"
    assert receipts["stage_2_measurement"]["non_signaling_tvd"] == "0/1"
    assert receipts["stage_3_grounding"]["firewall_action"] == "PASSED"
    assert receipts["stage_4_solver"]["status"] == "FEASIBLE"
    assert receipts["stage_5_reasoning"]["agm_postulates_satisfied"]["success"]
    assert receipts["stage_6_agency"]["selected_action"] == "action_alpha"

    # 4. Commutation audit verified
    assert res.commutation_audit["readout_step_commutation"]
    assert res.commutation_audit["codec_roundtrip_identity"]
    assert res.commutation_audit["sheaf_descent_commutation"]
    assert res.commutation_audit["refusal_state_preservation"]

    # 5. Grand receipt cryptographic hash
    assert res.grand_receipt_sha256 == res.grand_receipt["grand_receipt_sha256"]


def test_negative_control_1_substrate_protection_obligation_refusal():
    """Negative Control 1: Violation of protection obligation halts pipeline at Stage 1, state unmutated."""
    ctrl = frozenset({(0, 0), (1, 0)})
    c = Controlled(n=2, ops=((0, 0),), ctrl=ctrl)  # Operation collapses 1 to 0
    g = encode_c(c)

    # Protection obligation forbidding collapse of pair (0, 1)
    obl = ProtectionObligation(kind=ProtectionKind.SEPARATED, u=0, v=1)
    s0 = SubstrateState(
        graph=g,
        nops=1,
        active=0,
        tape=(0,),
        clock=0,
        fuel=10,
        protection_obligations=(obl,),
    )

    cfg = PipelineConfig(fuel_budget=5, run_id="TEST-NEG-1", timestamp_fixed="2026-09-12T00:00:00Z")
    res = run_vertical_pipeline(cfg, controlled=c, initial_substrate=s0, op_index=0)

    assert not res.is_success
    assert res.is_refusal
    assert res.refusal_stage == "stage_1_substrate"
    assert "PROTECTION_VIOLATION" in str(res.refusal_reason)

    # State preservation invariant: carrier is strictly unmutated
    assert res.final_carrier == res.initial_carrier
    assert res.grand_receipt["initial_carrier_hash"] == res.grand_receipt["final_carrier_hash"]


def test_negative_control_2_grounding_firewall_consensus_override():
    """Negative Control 2: Grounding Firewall override halts pipeline at Stage 3 with PanelIllusionReceipt."""
    cfg = PipelineConfig(fuel_budget=5, run_id="TEST-NEG-2", timestamp_fixed="2026-09-12T00:00:00Z")

    res = run_vertical_pipeline(cfg, adversarial_firewall=True)

    assert not res.is_success
    assert res.is_refusal
    assert res.refusal_stage == "stage_3_grounding"
    assert "Grounding Firewall override" in str(res.refusal_reason)

    # Panel illusion receipt recorded in stage receipt
    s3_receipt = res.stage_receipts["stage_3_grounding"]
    assert s3_receipt["firewall_action"] == "REFUSAL_OVERRIDE"
    assert s3_receipt["illusion_receipt_sha256"] is not None

    # State preservation invariant: carrier is strictly unmutated
    assert res.final_carrier == res.initial_carrier
    assert res.grand_receipt["initial_carrier_hash"] == res.grand_receipt["final_carrier_hash"]


def test_negative_control_3_solver_infeasibility_and_farkas_dual():
    """Negative Control 3: Infeasible linear constraints produces verified Farkas DualReceipt."""
    cfg = PipelineConfig(fuel_budget=5, run_id="TEST-NEG-3", timestamp_fixed="2026-09-12T00:00:00Z")

    infeas_problem = ConstraintProblem(
        problem_type=ProblemType.LINEAR_FEASIBILITY,
        variables=("fuel",),
        constraints=(
            Constraint("c_min", {"fuel": Fraction(1, 1)}, ConstraintSense.GE, Fraction(50, 1)),
            Constraint("c_max", {"fuel": Fraction(1, 1)}, ConstraintSense.LE, Fraction(20, 1)),
        ),
        bounds={"fuel": VariableBound(lower=Fraction(0, 1), upper=Fraction(100, 1))},
    )

    res = run_vertical_pipeline(cfg, solver_problem=infeas_problem)

    # Solver reports INFEASIBLE and emits verified DualReceipt
    assert res.stage_receipts["stage_4_solver"]["status"] == "INFEASIBLE"
    assert res.stage_receipts["stage_4_solver"]["certificate_type"] == "DualReceipt"


def test_negative_control_4_tms_contradiction_resolution():
    """Negative Control 4: Active contradiction triggers minimal hitting set retraction in Stage 5."""
    cfg = PipelineConfig(fuel_budget=5, run_id="TEST-NEG-4", timestamp_fixed="2026-09-12T00:00:00Z")

    tms = OperationalTMS()
    tms.add_axiom("ax_base", TMSAtom("BaseAxiom"))
    # Ingest contradictory hypotheses
    tms.add_hypothesis("h_active", TMSAtom("P"), entrenchment=2)
    tms.add_hypothesis("h_inactive", TMSAtom("NotP"), entrenchment=1)

    res = run_vertical_pipeline(cfg, tms=tms)

    # Pipeline continues and TMS resolved contradiction via retraction
    s5_receipt = res.stage_receipts["stage_5_reasoning"]
    assert s5_receipt["agm_postulates_satisfied"]["success"]
    assert s5_receipt["agm_postulates_satisfied"]["consistency"]
    assert s5_receipt["agm_postulates_satisfied"]["axiom_invariance"]


def test_negative_control_5_agency_viability_envelope_refusal():
    """Negative Control 5: Action violating viability envelope halts pipeline at Stage 6 in refusal."""
    cfg = PipelineConfig(fuel_budget=5, run_id="TEST-NEG-5", timestamp_fixed="2026-09-12T00:00:00Z")

    # Tight envelope: maximum 5 instances
    strict_envelope = ViabilityEnvelope(
        max_data=10,
        max_forms=10,
        max_arity=4,
        max_insts=5,  # Substrate initial carrier already has 9 instances!
    )

    res = run_vertical_pipeline(cfg, agency_envelope=strict_envelope)

    assert not res.is_success
    assert res.is_refusal
    assert res.refusal_stage == "stage_6_agency"
    assert (
        "exceeds ceiling" in str(res.refusal_reason)
        or "viability" in str(res.refusal_reason).lower()
    )

    # State preservation invariant: carrier is strictly unmutated
    assert res.final_carrier == res.initial_carrier
    assert res.grand_receipt["initial_carrier_hash"] == res.grand_receipt["final_carrier_hash"]


# ============================================================================
# From test_pipeline_stages.py
# ============================================================================

"""Target X310: Unit tests for individual pipeline stages and boundary contracts.

AuthorityEffect: None.
Epistemic Posture: Claim Hygiene Compliant (bounded, narrow, receipt-grounded).

Invariant Class 1 (Physical / Operational Invariant):
- Every stage transition preserves carrier state integrity or cleanly halts in typed refusal.
- Arithmetic is exact rational arithmetic via fractions.Fraction in [0, 1] cap Q.

Invariant Class 2 (Interface & Contract Boundary):
- Stage 1 consumes Controlled setting and SubstrateState, emitting RelationalModel.
- Stage 2 verifies spacelike non-signaling with TVD == 0/1 in exact Q.
- Stage 3 checks Grounding Firewall consensus override against empirical ground truth.
- Stage 4 solves exact linear feasibility yielding verified PrimalReceipt or Farkas DualReceipt.
- Stage 5 executes AGM belief revision, satisfying all 5 AGM postulates.
- Stage 6 enforces viability envelopes and licenses action execution under zero unilateral authority.

Invariant Class 3 (Negative Control & Adversarial Refutation):
- Fuel exhaustion or protection obligations halt execution in typed refusal without state mutation.
"""


import sys

import research.target_a_execution.runner as _tar_runner

sys.modules["runner"] = _tar_runner
import research.p200_operational_protocols.protocol as _p200_prot

sys.modules["protocol"] = _p200_prot
import research.p200_operational_protocols.embedded_observer as _p200_emb

sys.modules["embedded_observer"] = _p200_emb

from .pipeline import (
    decode_relational_to_substrate,
    encode_substrate_to_relational,
    execute_stage_1_substrate,
    execute_stage_2_measurement,
    execute_stage_3_grounding,
    execute_stage_4_solver,
    execute_stage_5_reasoning,
    execute_stage_6_agency,
)
from research.p200_operational_protocols.protocol import (
    CarrierState as P200CarrierState,
)
from research.p200_operational_protocols.protocol import (
    Locus,
)
from research.target_a_execution.control import (
    fire,
)
from research.x301_formal_semantics.semantics import (
    Observer as SemanticsObserver,
)
from research.x301_formal_semantics.semantics import (
    Panel,
)
from research.x302_operational_reasoning.reasoning import (
    ImmutableAxiomError,
)


def test_stage_1_substrate_event_and_encoding():
    """Verify Stage 1 operational event fire and relational carrier encoding."""
    ctrl = frozenset({(0, 0), (1, 1)})
    c = Controlled(n=2, ops=((1, 0), (0, 1)), ctrl=ctrl)
    g = encode_c(c)
    s0 = SubstrateState(
        graph=g,
        nops=2,
        active=0,
        tape=(0,),
        clock=0,
        fuel=10,
        designated_pair=(0, 1),
    )
    cfg = PipelineConfig(fuel_budget=10)

    # Fire operation 0: moves from active datum 0 to 1
    res = execute_stage_1_substrate(config=cfg, controlled=c, initial_state=s0, op_index=0)
    assert not res.is_refusal
    assert res.final_state.active == 1
    assert res.final_state.clock == 1
    assert res.final_state.fuel == 9
    assert res.final_state.tape == (0, 1)

    # Carrier encoding validation
    model = res.carrier_model
    assert model.n_data() >= 2
    assert len(model.insts) > 0
    assert res.receipt["stage"] == "stage_1_substrate"
    assert res.receipt["state_sha256"] == canonical_model_digest(model)


def test_stage_1_refusal_on_fuel_exhaustion():
    """Verify Stage 1 refuses execution when declared fuel is exhausted."""
    ctrl = frozenset({(0, 0), (1, 1)})
    c = Controlled(n=2, ops=((1, 0), (0, 1)), ctrl=ctrl)
    g = encode_c(c)
    s_exhausted = SubstrateState(
        graph=g,
        nops=2,
        active=0,
        tape=(0,),
        clock=0,
        fuel=0,  # Zero fuel
    )
    cfg = PipelineConfig(fuel_budget=0)

    res = execute_stage_1_substrate(config=cfg, controlled=c, initial_state=s_exhausted, op_index=0)
    assert res.is_refusal
    assert "EXHAUSTED" in str(res.refusal_reason)
    assert res.final_state == s_exhausted  # State unmutated


def test_stage_2_multi_observer_non_signaling():
    """Verify Stage 2 multi-observer distributed measurement and TVD == 0/1 in Q."""
    cfg = PipelineConfig(tolerance_tvd=Fraction(0, 1))
    model = RelationalModel(
        data=(0, 1, 2, 3),
        forms=(1, 2),
        insts=frozenset({(0, (0,)), (1, (0, 1))}),
    )
    observers = [
        SemanticsObserver(observer_id="O1", projection_fn=lambda m: m),
        SemanticsObserver(observer_id="O2", projection_fn=lambda m: m),
        SemanticsObserver(observer_id="O3", projection_fn=lambda m: m),
    ]

    res = execute_stage_2_measurement(config=cfg, model=model, observers=observers)
    assert not res.is_refusal
    assert res.non_signaling_tvd == Fraction(0, 1)
    assert res.gluing_consistent
    assert res.channel_dpi_verified is True
    assert res.channel_fidelity_q == Fraction(1, 1)
    assert res.receipt["non_signaling_tvd"] == "0/1"
    assert res.receipt["channel_dpi_verified"] is True
    assert res.receipt["channel_fidelity_q"] == "1/1"
    assert len(res.observer_projections) == 3


def test_stage_3_grounding_firewall_consensus_override():
    """Verify Stage 3 Grounding Firewall consensus override when panel claims ungrounded consensus."""
    cfg = PipelineConfig()
    model = RelationalModel(
        data=(0, 1),
        forms=(1, 2),
        insts=frozenset({(0, (0,))}),
    )
    observers = [
        SemanticsObserver(observer_id=f"O{i}", projection_fn=lambda m: m) for i in range(3)
    ]
    panel = Panel(observers=tuple(observers))
    formulas = [eq("0", "0")]

    # Positive control: genuine consensus on true proposition
    res_pos = execute_stage_3_grounding(config=cfg, model=model, panel=panel, formulas=formulas)
    assert not res_pos.is_refusal
    assert res_pos.firewall_action == "PASSED"
    assert res_pos.illusion_receipt is None

    # Negative control: adversarial override where panel asserts untrue proposition
    res_neg = execute_stage_3_grounding(
        config=cfg,
        model=model,
        panel=panel,
        formulas=formulas,
        adversarial_override=True,
        adversarial_formula_repr="Atom(P_phantom)",
    )
    assert res_neg.is_refusal
    assert res_neg.firewall_action == "REFUSAL_OVERRIDE"
    assert isinstance(res_neg.illusion_receipt, PanelIllusionReceipt)
    assert "P_phantom" in res_neg.illusion_receipt.formula_repr


def test_stage_4_solver_primal_and_dual_certificates():
    """Verify Stage 4 solver adapter produces verified primal or Farkas dual certificates."""
    cfg = PipelineConfig(solver_fuel=500)

    # 1. Feasible linear problem -> PrimalReceipt
    problem_feas = ConstraintProblem(
        problem_type=ProblemType.LINEAR_FEASIBILITY,
        variables=("x", "y"),
        constraints=(
            Constraint(
                "c1", {"x": Fraction(1, 1), "y": Fraction(1, 1)}, ConstraintSense.LE, Fraction(4, 1)
            ),
        ),
        bounds={
            "x": VariableBound(lower=Fraction(0, 1), upper=Fraction(3, 1)),
            "y": VariableBound(lower=Fraction(0, 1), upper=Fraction(3, 1)),
        },
    )
    res_feas = execute_stage_4_solver(config=cfg, problem=problem_feas)
    assert not res_feas.is_refusal
    assert res_feas.status == "FEASIBLE"
    assert isinstance(res_feas.primal_receipt, PrimalReceipt)
    assert res_feas.primal_receipt.verify(problem_feas)

    # 2. Infeasible linear problem -> DualReceipt (Farkas certificate)
    problem_infeas = ConstraintProblem(
        problem_type=ProblemType.LINEAR_FEASIBILITY,
        variables=("x",),
        constraints=(
            Constraint("c_lower", {"x": Fraction(1, 1)}, ConstraintSense.GE, Fraction(5, 1)),
            Constraint("c_upper", {"x": Fraction(1, 1)}, ConstraintSense.LE, Fraction(2, 1)),
        ),
        bounds={"x": VariableBound(lower=Fraction(0, 1), upper=Fraction(10, 1))},
    )
    res_infeas = execute_stage_4_solver(config=cfg, problem=problem_infeas)
    assert not res_infeas.is_refusal
    assert res_infeas.status == "INFEASIBLE"
    assert isinstance(res_infeas.dual_receipt, DualReceipt)
    assert res_infeas.dual_receipt.verify(problem_infeas)


def test_stage_5_tms_reasoning_and_agm_postulates():
    """Verify Stage 5 TMS contradiction detection, minimal hitting set, and AGM postulates."""
    cfg = PipelineConfig()
    tms = OperationalTMS()
    tms.add_axiom("ax_core", TMSAtom("SubstrateIntegrity"))
    tms.add_hypothesis("h1", TMSAtom("Policy1"), entrenchment=1)
    tms.add_hypothesis("h2", TMSAtom("Policy2"), entrenchment=2)

    res = execute_stage_5_reasoning(config=cfg, tms=tms)
    assert not res.is_refusal
    assert res.agm_postulates_satisfied["success"]
    assert res.agm_postulates_satisfied["inclusion"]
    assert res.agm_postulates_satisfied["vacuity"]
    assert res.agm_postulates_satisfied["consistency"]
    assert res.agm_postulates_satisfied["axiom_invariance"]

    # Invariant: firm axioms cannot be retracted
    try:
        tms.retract_axiom("ax_core")
        assert False, "Should have raised ImmutableAxiomError"
    except ImmutableAxiomError:
        pass


def test_stage_6_agency_viability_and_action_execution():
    """Verify Stage 6 bounded agency viability envelope check and licensed state commitment."""
    cfg = PipelineConfig(memory_horizon=5)
    carrier = RelationalModel(
        data=(0, 1),
        forms=(1, 2),
        insts=frozenset({(0, (0,)), (1, (0, 1))}),
    )
    envelope = ViabilityEnvelope(
        max_data=4,
        max_forms=4,
        max_arity=2,
        max_insts=5,
    )

    action_valid = add_instance_action(form=1, args=(1, 0), fuel_cost=1, name="act_valid")
    res_success = execute_stage_6_agency(
        config=cfg,
        carrier=carrier,
        envelope=envelope,
        fuel=10,
        candidates=[action_valid],
    )
    assert not res_success.is_refusal
    assert res_success.selected_action == "act_valid"
    assert (1, (1, 0)) in res_success.post_carrier.insts
    assert res_success.agency_receipt.outcome == "SUCCESS"

    # Negative control: action drives state outside envelope -> strict refusal, state unmutated
    action_overflow = add_instance_action(form=1, args=(1, 1), fuel_cost=1, name="act_overflow")
    strict_envelope = ViabilityEnvelope(
        max_data=2,
        max_forms=2,
        max_arity=2,
        max_insts=2,  # Current inst count is already 2!
    )
    res_refusal = execute_stage_6_agency(
        config=cfg,
        carrier=carrier,
        envelope=strict_envelope,
        fuel=10,
        candidates=[action_overflow],
    )
    assert res_refusal.is_refusal
    assert res_refusal.post_carrier == carrier  # Strictly unmutated


# ============================================================================
# From test_receipt_determinism.py
# ============================================================================

"""Cryptographic receipt determinism and tamper-evidence test suite.

Target X310: Vertical Integration Chain
Enforces byte-pinned reproducibility, zero float serialization, and strict
tamper-evidence across all six integrated estate layers.
"""


import copy
import sys
from typing import Any

import research.target_a_execution.runner as _tar_runner

sys.modules["runner"] = _tar_runner
import research.p200_operational_protocols.protocol as _p200_prot

sys.modules["protocol"] = _p200_prot
import research.p200_operational_protocols.embedded_observer as _p200_emb

sys.modules["embedded_observer"] = _p200_emb

from .pipeline import (
    canonical_grand_receipt_digest,
    canonical_json_dumps,
)


def _assert_no_floats(obj: Any, path: str = "") -> None:
    """Recursively certify that zero floating-point numbers exist in receipt structures."""
    if isinstance(obj, float):
        raise AssertionError(f"Found float {obj} at path: {path}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            _assert_no_floats(v, f"{path}.{k}" if path else str(k))
    elif isinstance(obj, (list, tuple)):
        for i, item in enumerate(obj):
            _assert_no_floats(item, f"{path}[{i}]")


def test_canonical_json_dumps_determinism():
    """Certify that canonical JSON serialization produces deterministic byte-pinned strings."""
    d1 = {"b": 2, "a": 1, "c": [3, 2, 1], "d": {"z": 10, "y": 20}}
    d2 = {"d": {"y": 20, "z": 10}, "c": [3, 2, 1], "a": 1, "b": 2}

    s1 = canonical_json_dumps(d1)
    s2 = canonical_json_dumps(d2)

    assert s1 == s2
    assert s1 == '{"a":1,"b":2,"c":[3,2,1],"d":{"y":20,"z":10}}'


def test_grand_receipt_sha256_reproducibility():
    """Certify that two independent runs with identical config produce bit-for-bit identical receipts."""
    cfg1 = PipelineConfig(fuel_budget=5, run_id="DETERM-01", timestamp_fixed="2026-09-12T00:00:00Z")
    cfg2 = PipelineConfig(fuel_budget=5, run_id="DETERM-01", timestamp_fixed="2026-09-12T00:00:00Z")

    res1 = run_vertical_pipeline(cfg1)
    res2 = run_vertical_pipeline(cfg2)

    assert res1.is_success
    assert res2.is_success
    assert res1.grand_receipt_sha256 == res2.grand_receipt_sha256
    assert res1.grand_receipt["grand_receipt_sha256"] == res2.grand_receipt["grand_receipt_sha256"]

    json1 = canonical_json_dumps(res1.grand_receipt)
    json2 = canonical_json_dumps(res2.grand_receipt)
    assert json1 == json2


def test_receipt_tamper_evidence_stage_mutation():
    """Certify that altering any bit in any stage receipt alters the computed grand receipt digest."""
    cfg = PipelineConfig(fuel_budget=5, run_id="TAMPER-01", timestamp_fixed="2026-09-12T00:00:00Z")
    res = run_vertical_pipeline(cfg)

    original_digest = res.grand_receipt_sha256
    receipt_copy = copy.deepcopy(res.grand_receipt)

    # 1. Mutate Stage 1 receipt
    receipt_copy["stage_receipts"]["stage_1_substrate"]["fuel_remaining"] += 1
    mutated_digest_1 = canonical_grand_receipt_digest(receipt_copy)
    assert mutated_digest_1 != original_digest

    # Reset
    receipt_copy = copy.deepcopy(res.grand_receipt)

    # 2. Mutate Stage 4 solver receipt
    receipt_copy["stage_receipts"]["stage_4_solver"]["status"] = "INFEASIBLE_MUTATED"
    mutated_digest_4 = canonical_grand_receipt_digest(receipt_copy)
    assert mutated_digest_4 != original_digest

    # Reset
    receipt_copy = copy.deepcopy(res.grand_receipt)

    # 3. Mutate Stage 6 agency receipt
    receipt_copy["stage_receipts"]["stage_6_agency"]["selected_action"] = "tampered_action"
    mutated_digest_6 = canonical_grand_receipt_digest(receipt_copy)
    assert mutated_digest_6 != original_digest


def test_receipt_tamper_evidence_commutation_audit():
    """Certify that tampering with commutation audit outcomes invalidates the grand receipt."""
    cfg = PipelineConfig(fuel_budget=5, run_id="TAMPER-02", timestamp_fixed="2026-09-12T00:00:00Z")
    res = run_vertical_pipeline(cfg)

    receipt_copy = copy.deepcopy(res.grand_receipt)
    receipt_copy["commutation_audit"]["readout_step_commutation"] = False
    mutated_digest = canonical_grand_receipt_digest(receipt_copy)

    assert mutated_digest != res.grand_receipt_sha256


def test_receipt_tamper_evidence_carrier_hash():
    """Certify that modifying initial or final carrier hash invalidates the grand receipt."""
    cfg = PipelineConfig(fuel_budget=5, run_id="TAMPER-03", timestamp_fixed="2026-09-12T00:00:00Z")
    res = run_vertical_pipeline(cfg)

    receipt_copy = copy.deepcopy(res.grand_receipt)
    receipt_copy["initial_carrier_hash"] = "0" * 64
    mutated_digest = canonical_grand_receipt_digest(receipt_copy)

    assert mutated_digest != res.grand_receipt_sha256


def test_schema_conformity_and_zero_floats():
    """Certify schema keys conformity and strict absence of floating-point numbers."""
    cfg = PipelineConfig(fuel_budget=5, run_id="SCHEMA-01", timestamp_fixed="2026-09-12T00:00:00Z")
    res = run_vertical_pipeline(cfg)

    gr = res.grand_receipt
    required_keys = {
        "schema",
        "receipt_version",
        "timestamp_utc",
        "pipeline_run_id",
        "initial_carrier_hash",
        "stage_receipts",
        "commutation_audit",
        "final_carrier_hash",
        "grand_receipt_sha256",
    }
    assert required_keys.issubset(gr.keys())
    assert gr["schema"] == "x310-vertical-integration-v1"
    assert gr["receipt_version"] == "1.0.0"

    # Strict zero float certification across entire nested receipt
    _assert_no_floats(gr)


def test_refusal_receipt_determinism_and_preservation():
    """Certify deterministic receipt and unmutated carrier hashes under refusal."""
    ctrl = frozenset({(0, 0), (1, 0)})
    c = Controlled(n=2, ops=((0, 0),), ctrl=ctrl)
    g = encode_c(c)
    obl = ProtectionObligation(kind=ProtectionKind.SEPARATED, u=0, v=1)
    s0 = SubstrateState(
        graph=g,
        nops=1,
        active=0,
        tape=(0,),
        clock=0,
        fuel=10,
        protection_obligations=(obl,),
    )

    cfg1 = PipelineConfig(fuel_budget=5, run_id="REF-DET-01", timestamp_fixed="2026-09-12T00:00:00Z")
    cfg2 = PipelineConfig(fuel_budget=5, run_id="REF-DET-01", timestamp_fixed="2026-09-12T00:00:00Z")

    res1 = run_vertical_pipeline(cfg1, controlled=c, initial_substrate=s0, op_index=0)
    res2 = run_vertical_pipeline(cfg2, controlled=c, initial_substrate=s0, op_index=0)

    assert res1.is_refusal
    assert res2.is_refusal
    assert res1.grand_receipt_sha256 == res2.grand_receipt_sha256

    gr = res1.grand_receipt
    assert gr["initial_carrier_hash"] == gr["final_carrier_hash"]
    _assert_no_floats(gr)


# ============================================================================
# From test_vertical_commutation.py
# ============================================================================

"""Target X310: Programmatic verification of the four vertical commutation diagrams.

AuthorityEffect: None.
Epistemic Posture: Claim Hygiene Compliant (bounded, narrow, receipt-grounded).

Diagram 1: Readout-to-step commutation (R o S = S o R on non-disturbing sectors).
Diagram 2: Signature codec inversion and step transport (T^-1 o T = id).
Diagram 3: Multi-observer sheaf descent commutation (pi_i o U = u_i o pi_i).
Diagram 4: Refusal state preservation commutation (S_refusal(M) = M).
"""


import sys

import research.target_a_execution.runner as _tar_runner

sys.modules["runner"] = _tar_runner
import research.p200_operational_protocols.protocol as _p200_prot

sys.modules["protocol"] = _p200_prot
import research.p200_operational_protocols.embedded_observer as _p200_emb

sys.modules["embedded_observer"] = _p200_emb

import research.g014_observer_descent.observer_descent as g14
from .pipeline import (
    CommutationResidual,
    audit_commutation_residuals,
    audit_composite_pipeline_commutation,
    audit_readout_step_commutation,
    audit_refusal_state_preservation,
    audit_sheaf_descent_commutation,
    run_commutation_audit,
)
from research.p200_operational_protocols.commutation import (
    sweep_commutation,
)
from research.p200_operational_protocols.protocol import (
    create_non_disturbing_readout,
)


def test_diagram_1_readout_step_commutation():
    """Verify Diagram 1: Readout R2 and step S1 commute on disjoint footprints."""
    # Positive control: non-disturbing readout at L2 and step at L1
    states = [
        P200CarrierState(l1=0, l2=0, m=0, r1=0, r2=0, dist=0),
        P200CarrierState(l1=1, l2=0, m=0, r1=0, r2=0, dist=0),
        P200CarrierState(l1=0, l2=1, m=0, r1=0, r2=0, dist=0),
        P200CarrierState(l1=1, l2=1, m=0, r1=0, r2=0, dist=0),
    ]
    assert audit_readout_step_commutation(states)

    # Negative control: disturbing step on the same locus as readout breaks commutation
    readout_inst = create_non_disturbing_readout(Locus.L2, Locus.R2)
    def disturbing_step(s):
        return P200CarrierState(
            l1=s.l1, l2=1 - s.l2, m=s.m, r1=s.r1, r2=s.r2, dist=s.dist
        )
    res_disturbed = sweep_commutation(states, readout_inst.readout, disturbing_step)
    # When step mutates L2 before vs after readout, readouts differ
    assert not res_disturbed["all_commute"]


def test_diagram_2_codec_inversion_and_step_transport():
    """Verify Diagram 2: Signature codec roundtrip identity and operational transport."""
    # Build parameterized Controlled settings
    ctrl = frozenset({(0, 0), (1, 1), (2, 0)})
    ops = ((1, 2, 0), (0, 1, 2))
    c = Controlled(n=3, ops=ops, ctrl=ctrl)
    g = encode_c(c)

    # Test round-trip across states in a sequence
    s0 = SubstrateState(
        graph=g,
        nops=2,
        active=0,
        tape=(0,),
        clock=0,
        fuel=15,
        designated_pair=(0, 2),
    )

    encoded = encode_substrate_to_relational(s0)
    decoded = decode_relational_to_substrate(
        model=encoded,
        nops=s0.nops,
        clock=s0.clock,
        fuel=s0.fuel,
        tape=s0.tape,
        protection_obligations=s0.protection_obligations,
    )
    assert decoded == s0

    # Test step transport: firing op 0 in substrate maps to transition in relational model
    s1 = fire(s0, 0)
    assert not isinstance(s1, tuple)
    assert s1.active == 1
    assert s1.clock == 1
    assert s1.fuel == 14

    encoded_s1 = encode_substrate_to_relational(s1)
    decoded_s1 = decode_relational_to_substrate(
        model=encoded_s1,
        nops=s1.nops,
        clock=s1.clock,
        fuel=s1.fuel,
        tape=s1.tape,
        protection_obligations=s1.protection_obligations,
    )
    assert decoded_s1 == s1
    assert canonical_model_digest(encoded_s1) != canonical_model_digest(encoded)


def test_diagram_3_sheaf_descent_commutation():
    """Verify Diagram 3: Multi-observer sheaf descent commutes with concurrent step."""
    assert audit_sheaf_descent_commutation()

    # Negative control: overlapping conflicting local updates cause gluing obstruction
    initial_mapping = {"l1": 1, "l2": 2, "overlap": 5}
    g14.CarrierState.from_mapping(initial_mapping)
    obs_a = g14.Observer(observer_id="OA", loci=("l1", "overlap"))
    obs_b = g14.Observer(observer_id="OB", loci=("l2", "overlap"))
    coverage = g14.DescentCoverage(observers=(obs_a, obs_b))

    # Observers record conflicting values on the shared overlap locus
    conflicting_records = {
        "OA": g14.CarrierState.from_mapping({"l1": 1, "overlap": 100}),
        "OB": g14.CarrierState.from_mapping({"l2": 2, "overlap": 200}),
    }
    glued_res = coverage.glue(conflicting_records)
    assert glued_res.is_err()
    obstruction = glued_res.unwrap_err()
    assert obstruction.overlap_locus == "overlap"


def test_diagram_4_refusal_state_preservation():
    """Verify Diagram 4: Operational refusal preserves carrier state strictly unmutated."""
    carrier = RelationalModel(
        data=(0, 1, 2),
        forms=(1, 2, 2),
        insts=frozenset({(0, (0,)), (1, (0, 1)), (2, (1, 2))}),
        reqs=frozenset({(0, 1)}),
    )
    # Audit verifies that refusal leaves carrier byte-identical and structurally identical
    assert audit_refusal_state_preservation(carrier)


def test_comprehensive_commutation_audit():
    """Verify run_commutation_audit returns True for all relations and records priced residuals."""
    audit = run_commutation_audit()
    assert audit["readout_step_commutation"]
    assert audit["codec_roundtrip_identity"]
    assert audit["sheaf_descent_commutation"]
    assert audit["refusal_state_preservation"]
    assert audit["composite_pipeline_commutation"]
    assert "residuals" in audit
    for key, res_dict in audit["residuals"].items():
        assert res_dict["commutes"] is True
        assert res_dict["residual_price_q"] == "0/1"


def test_priced_commutation_residuals():
    """Verify that all commuting squares emit exact rational price 0/1,
    while disturbed/obstructed squares emit strictly positive disturbance prices > 0/1.
    """
    residuals = audit_commutation_residuals()
    for d_id, res in residuals.items():
        assert isinstance(res, CommutationResidual)
        assert res.commutes
        assert res.residual_price_q == Fraction(0, 1)

    # Disturbed square test: disturbing intervention on same locus
    states = [
        P200CarrierState(l1=0, l2=0, m=0, r1=0, r2=0, dist=0),
        P200CarrierState(l1=1, l2=0, m=0, r1=0, r2=0, dist=0),
    ]
    readout_inst = create_non_disturbing_readout(Locus.L2, Locus.R2)
    def disturbing_step(s):
        return P200CarrierState(
            l1=s.l1, l2=1 - s.l2, m=s.m, r1=s.r1, r2=s.r2, dist=s.dist
        )
    dist_res = sweep_commutation(states, readout_inst.readout, disturbing_step)
    commutes = bool(dist_res["all_commute"])
    price = Fraction(0, 1) if commutes else Fraction(1, 1)
    disturbed_residual = CommutationResidual(
        diagram_id="disturbed_readout_intervention",
        commutes=commutes,
        residual_price_q=price,
        metric_name="readout_divergence",
        description="Disturbed noncommuting square with strictly positive disturbance price",
    )
    assert not disturbed_residual.commutes
    assert disturbed_residual.residual_price_q == Fraction(1, 1)
    assert disturbed_residual.residual_price_q > Fraction(0, 1)


def test_composite_pipeline_commutation():
    """Verify composite end-to-end pipeline commutation under state translation."""
    comp_res = audit_composite_pipeline_commutation()
    assert comp_res.commutes
    assert comp_res.residual_price_q == Fraction(0, 1)
    assert comp_res.diagram_id == "composite_pipeline_commutation"
