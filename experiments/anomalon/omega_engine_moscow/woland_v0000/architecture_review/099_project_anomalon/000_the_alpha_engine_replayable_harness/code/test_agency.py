"""Tests for 06_alpha_engine.code.agency (Target X303: Bounded Operational Agency)."""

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
# From test_causal_evaluation.py
# ============================================================================

"""Soviet invariant test suite for CausalEvaluator and MulticriteriaSelector.

Tested Invariants:
1. Invariant Class 1 (Counterfactual Non-Mutation): Ephemeral branch projection
   evaluates prospective candidate actions without mutating the base carrier state.
2. Invariant Class 1 (Exact Rational Valuation): Multi-criteria utility metrics
   (u_margin, u_fuel, u_goal) are computed in exact rational arithmetic in [0, 1] cap Q.
3. Invariant Class 1 (Pareto Dominance & Canonical Tie-Breaking): Dominated actions
   are eliminated from the Pareto frontier; ties among optimal actions are resolved
   deterministically by CanonKey ordering.
4. Invariant Class 2 (Separation of Roles): Proposal, evaluation, authority, and execution
   remain distinct operational stages.
5. Invariant Class 2 (Bounded Memory Horizon): Memory depth is strictly bounded at H
   with deterministic FIFO eviction preserving data processing bounds.

AuthorityEffect: None.
Epistemic Posture: Claim Hygiene Compliant (bounded, receipt-grounded).
"""


import sys

from .agency import (
    ActionEvaluation,
    ActionProposal,
    BoundedMemory,
    CandidateAction,
    CausalEvaluator,
    MemoryRecord,
    MulticriteriaSelector,
    ViabilityEnvelope,
    add_instance_action,
    canonical_model_digest,
    remove_instance_action,
)
from research.x301_formal_semantics.semantics import (
    Atom,
    Identity,
    RationalValuation,
    RelationalModel,
)


def _make_base_model() -> RelationalModel:
    return RelationalModel(
        data=("d0", "d1", "d2"),
        forms=(1, 2),
        insts=frozenset({(0, (0,))}),
        rules=frozenset(),
        reqs=frozenset(),
    )


# ---------------------------------------------------------------------------
# Invariant Class 1: Counterfactual Non-Mutation
# ---------------------------------------------------------------------------


def test_ephemeral_projection_preserves_base_state() -> None:
    """Invariant: Projecting a candidate action does not mutate the base carrier state."""
    base = _make_base_model()
    digest_before = canonical_model_digest(base)
    insts_before = frozenset(base.insts)

    evaluator = CausalEvaluator()
    action = add_instance_action(form=0, args=(1,), fuel_cost=2)

    # Perform counterfactual projection
    projected = evaluator.project(base, action)

    # Projected state has new instance
    assert (0, (1,)) in projected.insts
    assert len(projected.insts) == 2

    # Base state is strictly unmutated
    assert base.insts == insts_before
    assert (0, (1,)) not in base.insts
    assert canonical_model_digest(base) == digest_before


def test_causal_evaluation_leaves_base_state_untouched() -> None:
    """Invariant: Full candidate evaluation on an ephemeral branch does not mutate base state."""
    base = _make_base_model()
    digest_before = canonical_model_digest(base)

    env = ViabilityEnvelope(max_data=10, max_forms=5, max_arity=3, max_insts=10)
    evaluator = CausalEvaluator()
    action = add_instance_action(form=0, args=(2,), fuel_cost=1)

    eval_res = evaluator.evaluate_candidate(
        model=base,
        action=action,
        envelope=env,
        fuel_remaining=5,
        total_fuel=10,
    )

    assert eval_res.viable
    assert canonical_model_digest(base) == digest_before


# ---------------------------------------------------------------------------
# Invariant Class 2: Separation of Proposal vs Execution
# ---------------------------------------------------------------------------


def test_proposal_is_supply_shaped_zero_state_mutation() -> None:
    """Invariant: Creating an ActionProposal changes no carrier state."""
    base = _make_base_model()
    digest_before = canonical_model_digest(base)

    action1 = add_instance_action(form=0, args=(1,))
    action2 = remove_instance_action(form=0, args=(0,))
    proposal = ActionProposal(token="prop_1", offerings=(action1, action2))

    assert proposal.token == "prop_1"
    assert len(proposal.offerings) == 2
    assert canonical_model_digest(base) == digest_before


# ---------------------------------------------------------------------------
# Empirical Reference Discrimination
# ---------------------------------------------------------------------------


def test_empirical_reference_detection() -> None:
    """Invariant: Actions with observable relational effects have empirical reference;
    noop actions do not.
    """
    base = _make_base_model()
    evaluator = CausalEvaluator()

    # Action that adds an already existing instance is a noop
    noop_action = add_instance_action(form=0, args=(0,), name="noop_add_existing")
    assert not evaluator.check_empirical_reference(base, noop_action)

    # Action that adds a genuinely new instance has empirical reference
    real_action = add_instance_action(form=0, args=(1,), name="real_add")
    assert evaluator.check_empirical_reference(base, real_action)


# ---------------------------------------------------------------------------
# Invariant Class 1: Exact Rational Utility Metrics
# ---------------------------------------------------------------------------


def test_exact_rational_utility_metrics_zero_floats() -> None:
    """Invariant: Utility metrics u_margin, u_fuel, u_goal are strictly in [0, 1] cap Q."""
    base = _make_base_model()
    env = ViabilityEnvelope(max_data=6, max_forms=4, max_arity=3, max_insts=5)
    evaluator = CausalEvaluator()

    # Action costs 2 fuel out of 6 remaining, with total fuel 10
    action = add_instance_action(form=0, args=(1,), fuel_cost=2)

    eval_res = evaluator.evaluate_candidate(
        model=base,
        action=action,
        envelope=env,
        fuel_remaining=6,
        total_fuel=10,
        goal_formula=Identity("0", "0"),  # Evaluates to 1
    )

    assert eval_res.viable
    u_margin = eval_res.u_margin
    u_fuel = eval_res.u_fuel
    u_goal = eval_res.u_goal

    # Verify exact types
    assert isinstance(u_margin, Fraction)
    assert isinstance(u_fuel, Fraction)
    assert isinstance(u_goal, Fraction)
    assert not isinstance(u_margin, float)
    assert not isinstance(u_fuel, float)
    assert not isinstance(u_goal, float)

    # Check exact values:
    # In projected state: n_data=3, n_forms=2, insts=2. Ceilings: data=6, forms=4, insts=5.
    # Ratios: 3/6 = 1/2, 2/4 = 1/2, 2/5. Max ratio = 1/2. Margin = 1 - 1/2 = 1/2.
    assert u_margin == Fraction(1, 2)
    # Fuel: remaining after = 6 - 2 = 4. Total = 10. u_fuel = 4/10 = 2/5.
    assert u_fuel == Fraction(2, 5)
    # Goal: 1/1
    assert u_goal == Fraction(1, 1)


# ---------------------------------------------------------------------------
# Invariant Class 1: Pareto Dominance & Selection
# ---------------------------------------------------------------------------


def test_pareto_dominance_logic() -> None:
    """Invariant: u dominates v iff for all k u_k >= v_k and for some k u_k > v_k."""
    selector = MulticriteriaSelector()

    u = (Fraction(3, 4), Fraction(1, 2), Fraction(1, 1))
    v = (Fraction(1, 2), Fraction(1, 2), Fraction(1, 1))
    w = (Fraction(3, 4), Fraction(1, 2), Fraction(1, 1))  # identical to u
    z = (Fraction(1, 1), Fraction(1, 4), Fraction(1, 1))  # incomparable with u

    # u dominates v (strictly better in first coordinate, equal in rest)
    assert selector.dominates(u, v)
    assert not selector.dominates(v, u)

    # u does not dominate itself
    assert not selector.dominates(u, w)

    # u and z are incomparable (trade-off)
    assert not selector.dominates(u, z)
    assert not selector.dominates(z, u)


def test_pareto_frontier_filters_dominated_candidates() -> None:
    """Invariant: The Pareto frontier prunes dominated evaluations."""
    selector = MulticriteriaSelector()

    act1 = CandidateAction(name="a1", fuel_cost=1, delta_fn=lambda m: m)
    act2 = CandidateAction(name="a2", fuel_cost=2, delta_fn=lambda m: m)
    act3 = CandidateAction(name="a3", fuel_cost=3, delta_fn=lambda m: m)

    # e1 dominates e2; e3 is incomparable with e1
    e1 = ActionEvaluation(
        action=act1,
        viable=True,
        utilities=(Fraction(3, 4), Fraction(3, 4), Fraction(1, 1)),
    )
    e2 = ActionEvaluation(
        action=act2,
        viable=True,
        utilities=(Fraction(1, 2), Fraction(1, 2), Fraction(1, 1)),  # dominated by e1
    )
    e3 = ActionEvaluation(
        action=act3,
        viable=True,
        utilities=(Fraction(1, 1), Fraction(1, 2), Fraction(1, 1)),  # higher margin, lower fuel
    )

    frontier = selector.pareto_frontier([e1, e2, e3])
    names = [e.action.name for e in frontier]

    assert "a1" in names
    assert "a3" in names
    assert "a2" not in names  # Dominated candidate eliminated


def test_canonical_tie_breaking() -> None:
    """Invariant: When multiple Pareto-optimal actions share maximal utility,
    tie-breaking is deterministically resolved by canonical key order.
    """
    selector = MulticriteriaSelector(weights=(Fraction(1, 2), Fraction(1, 2), Fraction(0, 1)))

    # Two actions with identical utility vectors
    act_beta = CandidateAction(name="action_beta", fuel_cost=1, delta_fn=lambda m: m)
    act_alpha = CandidateAction(name="action_alpha", fuel_cost=1, delta_fn=lambda m: m)

    canon_beta = (2, (1,), ((0, (1,)),), (), ())
    canon_alpha = (2, (1,), ((0, (0,)),), (), ())

    e_beta = ActionEvaluation(
        action=act_beta,
        viable=True,
        utilities=(Fraction(1, 2), Fraction(1, 2), Fraction(1, 1)),
        canon_key=canon_beta,
    )
    e_alpha = ActionEvaluation(
        action=act_alpha,
        viable=True,
        utilities=(Fraction(1, 2), Fraction(1, 2), Fraction(1, 1)),
        canon_key=canon_alpha,
    )

    # Regardless of input presentation order, the canonical key winner is selected deterministically
    selected_1 = selector.select([e_beta, e_alpha])
    selected_2 = selector.select([e_alpha, e_beta])

    assert selected_1 is not None
    assert selected_2 is not None
    assert selected_1.action.name == selected_2.action.name
    # CanonKey canon_alpha sorts before canon_beta
    assert selected_1.action.name == "action_alpha"


# ---------------------------------------------------------------------------
# Invariant Class 2: Finite Memory Horizon & FIFO Eviction
# ---------------------------------------------------------------------------


def test_finite_memory_horizon_fifo_eviction() -> None:
    """Invariant: BoundedMemory of depth H deterministically retains at most H records,
    evicting the oldest record upon capacity overflow.
    """
    H = 3
    mem = BoundedMemory(horizon=H)
    assert len(mem) == 0
    assert not mem.is_full()

    def _rec(i: int) -> MemoryRecord:
        return MemoryRecord(
            step_index=i,
            pre_state_digest=f"pre_{i}",
            action_repr=f"act_{i}",
            readout=RationalValuation(Fraction(1, 1)),
            post_state_digest=f"post_{i}",
            fuel_cost=1,
        )

    mem = mem.append(_rec(1))
    mem = mem.append(_rec(2))
    assert len(mem) == 2
    assert not mem.is_full()

    mem = mem.append(_rec(3))
    assert len(mem) == 3
    assert mem.is_full()
    assert [r.step_index for r in mem.records] == [1, 2, 3]

    # Append 4th record: oldest (1) is evicted
    mem = mem.append(_rec(4))
    assert len(mem) == 3
    assert [r.step_index for r in mem.records] == [2, 3, 4]

    # Append 5th record: oldest (2) is evicted
    mem = mem.append(_rec(5))
    assert len(mem) == 3
    assert [r.step_index for r in mem.records] == [3, 4, 5]


# ============================================================================
# From test_licensing_firewall.py
# ============================================================================

"""Soviet invariant test suite for Alpha Engine Licensing, Grounding Firewall, and State Immutability.

Tested Invariants:
1. Invariant Class 1 (Zero Unilateral Authority): Carrier state cannot be mutated
   without an explicit metatheoretic License authorizing the action's canonical key.
2. Invariant Class 1 (Strict State Immutability on Refusal): Across every refusal path
   (fuel exhaustion, boundary violation, authorization denial, firewall override),
   the machine state is preserved strictly unmutated (state_after is state_before).
3. Invariant Class 1 (Grounding Firewall Consensus Override): When a multi-observer
   committee (N >= 3) unanimously certifies an action contradicted by ground carrier reality,
   the Grounding Firewall overrides the consensus, emits a PanelIllusionReceipt, and refuses.
4. Invariant Class 2 (Multi-Step Operational Lifecycle): Sequential agent transitions
   monotonically consume fuel, maintain FIFO memory records, and cleanly halt on budget exhaustion.
5. Invariant Class 3 (Cryptographic Determinism): Emitted AgencyReceipt audit structures
   produce deterministic, tamper-evident SHA-256 digests.

AuthorityEffect: None.
Epistemic Posture: Claim Hygiene Compliant (bounded, receipt-grounded).
"""


import sys

from .agency import (
    AbilitySet,
    ActionAuthorizer,
    AgencyReceipt,
    AgentController,
    LicensedDriver,
    RefusalReason,
    StableSubsystem,
    UnlicensedActionError,
    UtilityVector,
)
from research.x301_formal_semantics.semantics import (
    Observer,
    Panel,
    PanelIllusionReceipt,
)


def _make_model() -> RelationalModel:
    return RelationalModel(
        data=("d0", "d1", "d2"),
        forms=(1, 2),
        insts=frozenset({(0, (0,))}),
        rules=frozenset(),
        reqs=frozenset(),
    )


# ---------------------------------------------------------------------------
# Invariant Class 1: Zero Unilateral Mutation Authority
# ---------------------------------------------------------------------------


def test_zero_unilateral_mutation_authority() -> None:
    """Invariant: Attempting to apply an action without an authorized license raises
    UnlicensedActionError and leaves carrier state unmutated.
    """
    model = _make_model()
    digest_before = canonical_model_digest(model)

    driver = LicensedDriver()
    authorizer = ActionAuthorizer()

    action = add_instance_action(form=0, args=(1,), fuel_cost=1)
    projected = action.apply(model)
    correct_key = action.get_canon_key(projected)

    # 1. License with an empty authorization list
    empty_license = authorizer.issue_license([])
    with pytest.raises(UnlicensedActionError) as exc_info:
        driver.apply_licensed(model, action, empty_license)
    assert "not authorized" in str(exc_info.value)
    assert canonical_model_digest(model) == digest_before

    # 2. License authorizing a completely different key
    bogus_key = (99, (1,), (), (), ())
    wrong_license = authorizer.issue_license([bogus_key])
    with pytest.raises(UnlicensedActionError):
        driver.apply_licensed(model, action, wrong_license)
    assert canonical_model_digest(model) == digest_before

    # 3. Valid license authorizing the exact canonical key succeeds
    valid_license = authorizer.issue_license([correct_key])
    new_model = driver.apply_licensed(model, action, valid_license)
    assert (0, (1,)) in new_model.insts
    assert (0, (1,)) not in model.insts


# ---------------------------------------------------------------------------
# Invariant Class 1: Grounding Firewall Consensus Override
# ---------------------------------------------------------------------------


def test_grounding_firewall_overrides_illusory_committee_consensus() -> None:
    """Invariant: When an N >= 3 observer panel unanimously certifies a formula
    that is false on ground carrier reality, the Grounding Firewall overrides
    consensus, emits a PanelIllusionReceipt, and refuses the step.
    """
    # Create carrier where form 0 has no instance (0, (2,))
    model = _make_model()
    target_formula = Atom(rel="form_0", args=("2",))  # Checks (0, (2,)) in insts

    # Construct a panel of N = 3 observers with a shared ungrounded illusion:
    # They project the model as having the instance (0, (2,))
    def illusory_projection(m: RelationalModel) -> RelationalModel:
        return RelationalModel(
            data=m.data,
            forms=m.forms,
            insts=m.insts | {(0, (2,))},  # Illusory instance injected into observer projection
            rules=m.rules,
            reqs=m.reqs,
        )

    obs1 = Observer(observer_id="obs_alpha", projection_fn=illusory_projection)
    obs2 = Observer(observer_id="obs_beta", projection_fn=illusory_projection)
    obs3 = Observer(observer_id="obs_gamma", projection_fn=illusory_projection)
    panel = Panel(observers=(obs1, obs2, obs3))

    # Observers unanimously perceive target_formula as TRUE
    assert panel.has_positive_consensus(model, target_formula)

    # Candidate action adds instance (0, (1,)) which does not satisfy target_formula on carrier
    action = add_instance_action(form=0, args=(1,), fuel_cost=1)

    env = ViabilityEnvelope(max_data=10, max_forms=5, max_arity=3, max_insts=10)
    controller = AgentController(
        state=model,
        envelope=env,
        total_fuel=10,
        goal_formula=target_formula,
    )

    # Execute step under the illusory panel
    result = controller.step([action], panel=panel)

    # Firewall must intervene: step is refused!
    assert result.is_refusal
    assert not result.is_success
    assert result.reason == RefusalReason.FIREWALL_CONSENSUS_OVERRIDE

    # Carrier state is strictly unmutated
    assert result.state is model
    assert controller.state is model

    # Audit receipt is a valid PanelIllusionReceipt
    assert isinstance(result.receipt, PanelIllusionReceipt)
    assert result.receipt.panel_size == 3
    assert result.receipt.panel_verdict is True
    assert result.receipt.ground_truth_verdict is False
    assert result.receipt.verify_checksum()


# ---------------------------------------------------------------------------
# Invariant Class 1: Operational State Immutability on Refusal
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    "scenario",
    [
        "fuel_exhausted",
        "boundary_exceeded",
        "empty_candidates",
    ],
)
def test_refusal_state_immutability_matrix(scenario: str) -> None:
    """Invariant: In all refusal scenarios, result.state is state_before (exact reference identity)."""
    env = ViabilityEnvelope(max_data=3, max_forms=2, max_arity=2, max_insts=1)
    base_model = _make_model()

    if scenario == "fuel_exhausted":
        controller = AgentController(state=base_model, envelope=env, total_fuel=0)
        action = add_instance_action(form=0, args=(1,), fuel_cost=1)
        res = controller.step([action])
        assert res.is_refusal
        assert res.state is base_model

    elif scenario == "boundary_exceeded":
        controller = AgentController(state=base_model, envelope=env, total_fuel=10)
        # Adding an instance exceeds max_insts=1 (already has 1)
        violating_action = add_instance_action(form=0, args=(1,), fuel_cost=1)
        res = controller.step([violating_action])
        assert res.is_refusal
        assert res.state is base_model

    elif scenario == "empty_candidates":
        controller = AgentController(state=base_model, envelope=env, total_fuel=10)
        res = controller.step([])
        assert res.is_refusal
        assert res.state is base_model


# ---------------------------------------------------------------------------
# Invariant Class 2: Multi-Step Operational Lifecycle
# ---------------------------------------------------------------------------


def test_multi_step_agent_lifecycle() -> None:
    """Invariant: Sequential operational steps consume fuel monotonically,
    record transitions in bounded memory, and cleanly refuse when fuel reaches 0.
    """
    env = ViabilityEnvelope(
        max_data=10,
        max_forms=5,
        max_arity=3,
        max_insts=10,
    )
    initial_state = _make_model()
    total_fuel = 3

    controller = AgentController(
        state=initial_state,
        envelope=env,
        total_fuel=total_fuel,
        memory_horizon=5,
    )

    # Step 1: Add instance (0, (1,)) at cost 1
    act1 = add_instance_action(form=0, args=(1,), fuel_cost=1, name="step_1_add")
    res1 = controller.step([act1])
    assert res1.is_success
    assert controller.fuel == 2
    assert len(controller.memory) == 1
    assert (0, (1,)) in controller.state.insts

    # Step 2: Add instance (0, (2,)) at cost 2
    act2 = add_instance_action(form=0, args=(2,), fuel_cost=2, name="step_2_add")
    res2 = controller.step([act2])
    assert res2.is_success
    assert controller.fuel == 0
    assert len(controller.memory) == 2
    assert (0, (2,)) in controller.state.insts

    # Step 3: Attempt another action with 0 fuel remaining -> Clean refusal
    act3 = add_instance_action(form=1, args=(0, 1), fuel_cost=1, name="step_3_fail")
    state_before_refusal = controller.state
    res3 = controller.step([act3])

    assert res3.is_refusal
    assert res3.reason == RefusalReason.FUEL_EXHAUSTED
    assert res3.state is state_before_refusal
    # Memory was not incremented on refusal
    assert len(controller.memory) == 2


# ---------------------------------------------------------------------------
# Invariant Class 3: Deterministic Cryptographic Receipts
# ---------------------------------------------------------------------------


def test_deterministic_agency_receipt_digest() -> None:
    """Invariant: AgencyReceipt produces deterministic, tamper-evident SHA-256 digests."""
    r1 = AgencyReceipt.create(
        step_index=0,
        outcome="SUCCESS",
        pre_state_sha256="abc123pre",
        post_state_sha256="def456post",
        fuel_before=10,
        fuel_after=9,
        action_repr="add_inst(0, (1,))",
        timestamp="2026-09-12T00:00:00Z",
    )
    r2 = AgencyReceipt.create(
        step_index=0,
        outcome="SUCCESS",
        pre_state_sha256="abc123pre",
        post_state_sha256="def456post",
        fuel_before=10,
        fuel_after=9,
        action_repr="add_inst(0, (1,))",
        timestamp="2026-09-12T00:00:00Z",
    )

    # Identical inputs produce identical byte-pinned SHA-256 receipts
    assert r1.receipt_sha256 == r2.receipt_sha256
    assert len(r1.receipt_sha256) == 64
    assert r1.receipt_sha256 == r1.compute_sha256()

    # Tampering with any field alters the digest
    r_tampered = AgencyReceipt(
        schema=r1.schema,
        timestamp=r1.timestamp,
        step_index=r1.step_index,
        outcome=r1.outcome,
        refusal_reason=r1.refusal_reason,
        action_repr=r1.action_repr,
        pre_state_sha256=r1.pre_state_sha256,
        post_state_sha256="tampered_post_state",
        fuel_before=r1.fuel_before,
        fuel_after=r1.fuel_after,
        receipt_sha256=r1.receipt_sha256,
    )
    assert r_tampered.compute_sha256() != r1.receipt_sha256


def test_independent_authorizer_policy_denial() -> None:
    """Invariant: An independent authorizer policy can deny licensing even when
    candidate actions are viable, returning AUTHORIZATION_DENIED and preserving state.
    """
    model = _make_model()
    env = ViabilityEnvelope(max_data=10, max_forms=5, max_arity=3, max_insts=10)
    action = add_instance_action(form=0, args=(1,), fuel_cost=1)

    # Authorizer with a strict policy denying all actions
    strict_authorizer = ActionAuthorizer(policy=lambda eval: False)
    controller = AgentController(
        state=model,
        envelope=env,
        total_fuel=10,
        authorizer=strict_authorizer,
    )

    res = controller.step([action])
    assert res.is_refusal
    assert res.reason == RefusalReason.AUTHORIZATION_DENIED
    assert res.state is model


def test_ability_set_boundary_filtering() -> None:
    """Invariant: AbilitySet defines the physical capability boundary, filtering proposals
    prior to evaluation and refusing when no candidate action is within ability.
    """
    model = _make_model()
    env = ViabilityEnvelope(max_data=10, max_forms=5, max_arity=3, max_insts=10)
    act_allowed = add_instance_action(form=0, args=(1,), fuel_cost=1, name="allowed_action")
    act_forbidden = add_instance_action(form=0, args=(2,), fuel_cost=1, name="forbidden_action")

    ability = AbilitySet(admissible_actions=(act_allowed,))
    controller = AgentController(
        state=model,
        envelope=env,
        total_fuel=10,
        abilities=ability,
    )

    # Only forbidden action proposed -> refused with NO_CANDIDATE_ACTIONS
    res1 = controller.step([act_forbidden])
    assert res1.is_refusal
    assert res1.reason == RefusalReason.NO_CANDIDATE_ACTIONS
    assert res1.state is model

    # Allowed action proposed -> succeeds
    res2 = controller.step([act_allowed])
    assert res2.is_success
    assert res2.selected_action.name == "allowed_action"


def test_stable_subsystem_preservation() -> None:
    """Invariant: StableSubsystem defines protected carrier loci that cannot be mutated
    without violating the viability envelope.
    """
    subsystem = StableSubsystem(
        protected_data=frozenset({0}),
        protected_forms=frozenset({1}),
    )
    env = ViabilityEnvelope(
        max_data=10,
        max_forms=5,
        max_arity=3,
        max_insts=10,
        subsystem=subsystem,
    )

    # Valid model containing protected loci
    model = RelationalModel(
        data=(0, 1, 2),
        forms=(1, 2),
        insts=frozenset({(0, (0,))}),
    )
    viable, _ = env.check_viability(model)
    assert viable

    # Model missing protected data locus 0
    bad_model_data = RelationalModel(
        data=(1, 2),
        forms=(1, 2),
        insts=frozenset(),
    )
    viable_data, reason_data = env.check_viability(bad_model_data)
    assert not viable_data
    assert "Subsystem stability violation" in reason_data
    assert "Stable subsystem data sort element missing: 0" in reason_data


def test_utility_vector_pareto_dominance() -> None:
    """Invariant: UtilityVector exact rational algebra correctly determines Pareto dominance."""
    u1 = UtilityVector(Fraction(3, 4), Fraction(3, 4), Fraction(1, 1))
    u2 = UtilityVector(Fraction(1, 2), Fraction(1, 2), Fraction(1, 1))
    u3 = UtilityVector(Fraction(3, 4), Fraction(3, 4), Fraction(1, 1))
    u4 = UtilityVector(Fraction(1, 1), Fraction(1, 4), Fraction(1, 1))

    assert u1.dominates(u2)
    assert not u2.dominates(u1)
    assert not u1.dominates(u3)
    assert not u1.dominates(u4)
    assert not u4.dominates(u1)
    assert u1.as_tuple() == (Fraction(3, 4), Fraction(3, 4), Fraction(1, 1))


# ============================================================================
# From test_viability_envelope.py
# ============================================================================

"""Soviet invariant test suite for ViabilityEnvelope and RefusalSemantics.

Tested Invariants:
1. Invariant Class 1 (Operational Immutability): On operational refusal, the carrier
   state is preserved strictly unmutated (state_after is state_before).
2. Invariant Class 1 (Monotonic Invariant Preservation): Imposed separation requirements
   are preserved monotonically, and required pairs maintain distinct observable profiles.
3. Invariant Class 2 (Resource Ceilings): Carrier states exceeding hard resource bounds
   (data sort, form declarations, arity limits, instance set cardinality) are rejected.
4. Invariant Class 2 (Core Sort Inhabitation): Carrier states with empty core sorts are rejected.
5. Invariant Class 3 (Negative Controls & Fuel Exhaustion): Fuel exhaustion (fuel = 0)
   triggers typed refusal without state modification.

AuthorityEffect: None.
Epistemic Posture: Claim Hygiene Compliant (bounded, receipt-grounded).
"""


import sys

import pytest


def _make_sample_model(
    n_data: int = 3,
    forms: tuple[int, ...] = (1, 2),
    insts: tuple[tuple[int, tuple[int, ...]], ...] = (),
    reqs: tuple[tuple[int, int], ...] = (),
) -> RelationalModel:
    """Helper to construct a valid relational carrier state."""
    data = tuple(f"d{i}" for i in range(n_data))
    return RelationalModel(
        data=data,
        forms=forms,
        insts=frozenset(insts),
        rules=frozenset(),
        reqs=frozenset(reqs),
    )


# ---------------------------------------------------------------------------
# Invariant Class 2: Core Sort Non-Empty Requirements
# ---------------------------------------------------------------------------


def test_core_sort_non_empty_data() -> None:
    """Invariant: Data sort count must be at least min_data."""
    env = ViabilityEnvelope(
        max_data=10,
        max_forms=5,
        max_arity=3,
        max_insts=20,
        min_data=2,
        min_forms=1,
    )
    # Empty data sort
    m_empty = RelationalModel(data=(), forms=(1,))
    is_ok, reason = env.check_viability(m_empty)
    assert not is_ok
    assert reason is not None
    assert "below minimum" in reason

    # Single datum when minimum is 2
    m_one = RelationalModel(data=("d0",), forms=(1,))
    is_ok, _ = env.check_viability(m_one)
    assert not is_ok

    # Two data satisfies minimum
    m_valid = _make_sample_model(n_data=2)
    is_ok, _ = env.check_viability(m_valid)
    assert is_ok


def test_core_sort_non_empty_forms() -> None:
    """Invariant: Form sort count must be at least min_forms."""
    env = ViabilityEnvelope(
        max_data=10,
        max_forms=5,
        max_arity=3,
        max_insts=20,
        min_data=1,
        min_forms=1,
    )
    m_no_forms = RelationalModel(data=("d0",), forms=())
    is_ok, reason = env.check_viability(m_no_forms)
    assert not is_ok
    assert reason is not None
    assert "Form sort count" in reason


# ---------------------------------------------------------------------------
# Invariant Class 2: Resource Ceilings
# ---------------------------------------------------------------------------


def test_resource_ceilings_data_sort() -> None:
    """Invariant: Data sort cardinality must not exceed max_data."""
    env = ViabilityEnvelope(
        max_data=4,
        max_forms=5,
        max_arity=3,
        max_insts=20,
    )
    m_boundary = _make_sample_model(n_data=4)
    assert env.is_viable(m_boundary)

    m_exceeded = _make_sample_model(n_data=5)
    is_ok, reason = env.check_viability(m_exceeded)
    assert not is_ok
    assert reason is not None
    assert "exceeds ceiling" in reason


def test_resource_ceilings_forms_count() -> None:
    """Invariant: Form declarations count must not exceed max_forms."""
    env = ViabilityEnvelope(
        max_data=10,
        max_forms=2,
        max_arity=3,
        max_insts=20,
    )
    m_valid = _make_sample_model(forms=(1, 2))
    assert env.is_viable(m_valid)

    m_exceeded = _make_sample_model(forms=(1, 2, 1))
    is_ok, reason = env.check_viability(m_exceeded)
    assert not is_ok
    assert reason is not None
    assert "Form sort count" in reason


def test_resource_ceilings_form_arity() -> None:
    """Invariant: Every form arity must not exceed max_arity."""
    env = ViabilityEnvelope(
        max_data=10,
        max_forms=5,
        max_arity=2,
        max_insts=20,
    )
    m_valid = _make_sample_model(forms=(1, 2))
    assert env.is_viable(m_valid)

    m_exceeded = _make_sample_model(forms=(1, 3))
    is_ok, reason = env.check_viability(m_exceeded)
    assert not is_ok
    assert reason is not None
    assert "Form arity exceeds ceiling" in reason


def test_resource_ceilings_instances_cardinality() -> None:
    """Invariant: Instances dictionary size must not exceed max_insts."""
    env = ViabilityEnvelope(
        max_data=10,
        max_forms=5,
        max_arity=2,
        max_insts=2,
    )
    insts_valid = ((0, (0,)), (0, (1,)))
    m_valid = _make_sample_model(insts=insts_valid)
    assert env.is_viable(m_valid)

    insts_exceeded = ((0, (0,)), (0, (1,)), (0, (2,)))
    m_exceeded = _make_sample_model(insts=insts_exceeded)
    is_ok, reason = env.check_viability(m_exceeded)
    assert not is_ok
    assert reason is not None
    assert "Instance count" in reason


# ---------------------------------------------------------------------------
# Invariant Class 1 & 3: Monotonic Separation Requirements
# ---------------------------------------------------------------------------


def test_monotonic_separation_requirement_preservation() -> None:
    """Invariant: State must retain all declared required separation pairs."""
    env = ViabilityEnvelope(
        max_data=10,
        max_forms=5,
        max_arity=2,
        max_insts=20,
        required_reqs=frozenset({(0, 1)}),
    )
    # Model with required separation pair (and instance separating them)
    m_valid = _make_sample_model(
        n_data=3,
        insts=((0, (0,)),),  # datum 0 is in form 0; datum 1 is not -> separable
        reqs=((0, 1),),
    )
    assert env.is_viable(m_valid)

    # Model missing required separation pair
    m_missing = _make_sample_model(
        n_data=3,
        insts=((0, (0,)),),
        reqs=(),
    )
    is_ok, reason = env.check_viability(m_missing)
    assert not is_ok
    assert reason is not None
    assert "missing required separation pairs" in reason


def test_separation_collapse_detection() -> None:
    """Negative Control: Required separation pair with identical context profiles is refused."""
    env = ViabilityEnvelope(
        max_data=10,
        max_forms=5,
        max_arity=2,
        max_insts=20,
        required_reqs=frozenset({(0, 1)}),
    )
    # Model where datum 0 and datum 1 have identical profiles (no instances distinguish them)
    m_collapsed = _make_sample_model(
        n_data=3,
        insts=(),  # neither datum 0 nor 1 appears in any instance -> identical profiles!
        reqs=((0, 1),),
    )
    is_ok, reason = env.check_viability(m_collapsed)
    assert not is_ok
    assert reason is not None
    assert "collapsed" in reason


# ---------------------------------------------------------------------------
# Invariant Class 1: Firm Structural Invariants
# ---------------------------------------------------------------------------


def test_firm_structural_invariants() -> None:
    """Invariant: Firm invariant formulas must evaluate to TRUE (1 in Q)."""
    # Firm invariant: Identity("0", "0") is always TRUE
    inv_tautology = Identity("0", "0")
    # Firm invariant: Identity("0", "1") is FALSE
    inv_contradiction = Identity("0", "1")

    env_valid = ViabilityEnvelope(
        max_data=10,
        max_forms=5,
        max_arity=2,
        max_insts=20,
        firm_invariants=(inv_tautology,),
    )
    m = _make_sample_model()
    assert env_valid.is_viable(m)

    env_invalid = ViabilityEnvelope(
        max_data=10,
        max_forms=5,
        max_arity=2,
        max_insts=20,
        firm_invariants=(inv_contradiction,),
    )
    is_ok, reason = env_invalid.check_viability(m)
    assert not is_ok
    assert reason is not None
    assert "Firm invariant violated" in reason


# ---------------------------------------------------------------------------
# Exact Rational Arithmetic Discipline
# ---------------------------------------------------------------------------


def test_exact_rational_margin_zero_floats() -> None:
    """Invariant: Viability margin must be computed in exact Fraction in [0, 1] cap Q."""
    env = ViabilityEnvelope(
        max_data=10,
        max_forms=10,
        max_arity=3,
        max_insts=10,
    )
    m = _make_sample_model(n_data=3, forms=(1, 2), insts=((0, (0,)),))
    margin = env.compute_margin(m)

    assert isinstance(margin, Fraction)
    # |data|/10 = 3/10, |forms|/10 = 2/10, |insts|/10 = 1/10
    # max ratio = 3/10; margin = 1 - 3/10 = 7/10
    assert margin == Fraction(7, 10)
    assert not isinstance(margin, float)


# ---------------------------------------------------------------------------
# Invariant Class 1 & 3: Refusal Semantics & Strict State Immutability
# ---------------------------------------------------------------------------


def test_refusal_on_envelope_boundary_preserves_state() -> None:
    """Invariant: When all candidate actions exceed the viability envelope,
    the controller emits StepResult.refusal and preserves carrier state strictly unmutated.
    """
    env = ViabilityEnvelope(
        max_data=3,
        max_forms=2,
        max_arity=2,
        max_insts=1,  # ceiling allows at most 1 instance
    )
    initial_model = _make_sample_model(n_data=3, forms=(1,), insts=((0, (0,)),))
    assert env.is_viable(initial_model)

    controller = AgentController(
        state=initial_model,
        envelope=env,
        total_fuel=10,
    )

    # Candidate action adds a second instance, exceeding max_insts=1
    action_violator = add_instance_action(form=0, args=(1,), fuel_cost=1)
    result = controller.step([action_violator])

    # Result must be typed refusal
    assert result.is_refusal
    assert not result.is_success
    assert result.reason == RefusalReason.VIABILITY_BOUNDARY_EXCEEDED

    # Crucial property: state_after is state_before (strict reference identity)
    assert result.state is initial_model
    assert controller.state is initial_model


def test_refusal_on_fuel_exhaustion_preserves_state() -> None:
    """Invariant: When operational fuel is exhausted (fuel = 0),
    the controller emits StepResult.refusal and preserves carrier state strictly unmutated.
    """
    env = ViabilityEnvelope(
        max_data=10,
        max_forms=5,
        max_arity=3,
        max_insts=20,
    )
    initial_model = _make_sample_model(n_data=3, forms=(1,))

    controller = AgentController(
        state=initial_model,
        envelope=env,
        total_fuel=0,  # Zero initial fuel
    )

    valid_action = add_instance_action(form=0, args=(0,), fuel_cost=1)
    result = controller.step([valid_action])

    assert result.is_refusal
    assert result.reason == RefusalReason.FUEL_EXHAUSTED
    assert result.state is initial_model
    assert controller.state is initial_model
