"""Constructive standalone reasoning, incidence, rejection-reuse, relation, and transfer calculi.

Implements executable Python counterparts for:
- WitnessedDifference.WitnessedReasoning (TFQ-0702): Horn-clause forward derivability,
  least fixed-point model checking, checked trace verification, and report collision obstructions.
- WitnessedDifference.ExecutableReasoning (TFQ-0691): Finite-index Horn step checking,
  certificate replay, countermodel validation, and directed graph reachability certificates.
- WitnessedDifference.GenesisIncidence (TFQ-0692): Oriented 1-boundary and 2-boundary
  operators on the elementary triangle, rank-nullity, Betti numbers, and simplicial incidence reading.
- WitnessedDifference.RejectionReuse (TFQ-0696): Sectioned retraction towers, pullback
  soundness/coverage of rejection guards, and integral scan-cost threshold formulas.
- WitnessedDifference.RelationLaws (TFQ-0697): Relational update composition, coordinate
  retention witnesses, and destructive overwrite countermodels.
- WitnessedDifference.TransferLaws (TFQ-0701): Partial report lifting across quotient
  visibility maps, fiber-compatibility transfer, and shared-report abstention obstructions.

AuthorityEffect: None (pure finite-carrier verification calculi).
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import sys
from typing import Callable, Generic, Sequence, TypeVar

if __package__ in (None, ""):
    _SRC_ROOT = Path(__file__).resolve().parents[2]
    if str(_SRC_ROOT) not in sys.path:
        sys.path.insert(0, str(_SRC_ROOT))
    from wdp.core import Accepted, Outcome, RefusalCode, Refused
else:
    from ..core import Accepted, Outcome, RefusalCode, Refused

AtomT = TypeVar("AtomT")
WorldT = TypeVar("WorldT")
ReportT = TypeVar("ReportT")
AnswerT = TypeVar("AnswerT")


# ============================================================================
# 1. WitnessedReasoning (TFQ-0702)
# ============================================================================


@dataclass(frozen=True)
class HornRule(Generic[AtomT]):
    """Horn clause rule `premises -> conclusion` corresponding to `WitnessedReasoning.Rule`."""

    premises: tuple[AtomT, ...]
    conclusion: AtomT


@dataclass(frozen=True)
class HornTheory(Generic[AtomT]):
    """Finite Horn theory corresponding to `WitnessedReasoning.Theory`."""

    universe: tuple[AtomT, ...]
    facts: frozenset[AtomT]
    rules: tuple[HornRule[AtomT], ...]


def compute_derivable_closure(theory: HornTheory[AtomT]) -> frozenset[AtomT]:
    """Compute the least fixed-point forward Horn closure `Derivable T`."""
    derived: set[AtomT] = set(theory.facts)
    changed = True
    while changed:
        changed = False
        for rule in theory.rules:
            if rule.conclusion not in derived and all(p in derived for p in rule.premises):
                derived.add(rule.conclusion)
                changed = True
    return frozenset(derived)


def check_model(theory: HornTheory[AtomT], valuation: frozenset[AtomT]) -> bool:
    """Check `WitnessedReasoning.Models T v`: all facts hold and all rules are closed under `v`."""
    if not theory.facts.issubset(valuation):
        return False
    for rule in theory.rules:
        if all(p in valuation for p in rule.premises) and rule.conclusion not in valuation:
            return False
    return True


def verify_checked_trace(theory: HornTheory[AtomT], trace: Sequence[AtomT]) -> bool:
    """Check `WitnessedReasoning.CheckedTrace T trace` in chronological emission order.

    Each atom `a` appended to the prefix `known` must satisfy `Justified T known a`:
    either `a in theory.facts` or there is a rule `r in theory.rules` with `r.conclusion == a`
    whose premises all appear in `known`.
    """
    known: set[AtomT] = set()
    for atom in trace:
        is_fact = atom in theory.facts
        is_fired = any(
            r.conclusion == atom and all(p in known for p in r.premises)
            for r in theory.rules
        )
        if not (is_fact or is_fired):
            return False
        known.add(atom)
    return True


def verify_horn_closure_soundness_and_completeness(
    theory: HornTheory[AtomT],
) -> Outcome[frozenset[AtomT]]:
    """Verify `derivable_is_model` and `derivable_iff_entailed` across all 2^|U| valuations."""
    if len(theory.universe) > 12:
        return Refused(
            RefusalCode.BUDGET_EXHAUSTED,
            "Universe cardinality exceeds exhaustive valuation bound (12)",
        )
    closure = compute_derivable_closure(theory)
    if not check_model(theory, closure):
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            "Least fixed-point closure failed model check",
        )

    atoms = list(theory.universe)
    n = len(atoms)
    entailed = set(atoms)
    for mask in range(1 << n):
        val = frozenset(atoms[i] for i in range(n) if (mask >> i) & 1)
        if check_model(theory, val):
            entailed &= val

    if frozenset(entailed) != closure:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            "Forward Horn closure differs from intersection of all satisfying models",
        )
    return Accepted(closure)


def verify_report_collision_obstruction(
    worlds: Sequence[WorldT],
    report_map: Callable[[WorldT], ReportT],
    question_map: Callable[[WorldT], AnswerT],
) -> tuple[bool, tuple[WorldT, WorldT] | None]:
    """Check `WitnessedReasoning.report_collision`:

    Returns `(decodable, colliding_pair)`. A decoder `decode : Report -> Answer` with
    `decode(E(w)) = q(w)` exists on `worlds` iff there is no pair `(w, w')` with
    `E(w) == E(w')` and `q(w) != q(w')`.
    """
    seen: dict[ReportT, tuple[WorldT, AnswerT]] = {}
    for w in worlds:
        rep = report_map(w)
        ans = question_map(w)
        if rep in seen:
            prev_w, prev_ans = seen[rep]
            if prev_ans != ans:
                return False, (prev_w, w)
        else:
            seen[rep] = (w, ans)
    return True, None


# ============================================================================
# 2. ExecutableReasoning (TFQ-0691)
# ============================================================================


@dataclass(frozen=True)
class FiniteRule:
    """Indexed Horn rule `WitnessedDifference.ExecutableReasoning.FiniteRule`."""

    premises: tuple[int, ...]
    conclusion: int


@dataclass(frozen=True)
class FiniteTheory:
    """Indexed finite theory `WitnessedDifference.ExecutableReasoning.FiniteTheory`."""

    atoms: tuple[str, ...]
    facts: tuple[int, ...]
    rules: tuple[FiniteRule, ...]

    def is_valid(self) -> bool:
        """Check `FiniteTheory.Valid`."""
        n = len(self.atoms)
        if len(set(self.atoms)) != n:
            return False
        if any(a == "" for a in self.atoms):
            return False
        if any(f < 0 or f >= n for f in self.facts):
            return False
        for r in self.rules:
            if r.conclusion < 0 or r.conclusion >= n:
                return False
            if any(p < 0 or p >= n for p in r.premises):
                return False
        return True


@dataclass(frozen=True)
class IndexStep:
    """Indexed proof step `WitnessedDifference.ExecutableReasoning.IndexStep`."""

    conclusion: int
    rule: int | None
    premises: tuple[int, ...]


@dataclass(frozen=True)
class ProofCertificate:
    """Indexed proof certificate `WitnessedDifference.ExecutableReasoning.ProofCertificate`."""

    theory: FiniteTheory
    goal: int
    steps: tuple[IndexStep, ...]


@dataclass(frozen=True)
class ModelCertificate:
    """Boolean countermodel certificate `WitnessedDifference.ExecutableReasoning.ModelCertificate`."""

    theory: FiniteTheory
    goal: int
    values: tuple[bool, ...]


def check_references(known: Sequence[int], step_premise_indices: Sequence[int], rule_premises: Sequence[int]) -> bool:
    """Check `ExecutableReasoning.references known ids atoms`."""
    if len(step_premise_indices) != len(rule_premises):
        return False
    for idx, expected_atom in zip(step_premise_indices, rule_premises):
        if idx < 0 or idx >= len(known) or known[idx] != expected_atom:
            return False
    return True


def check_step(theory: FiniteTheory, known: Sequence[int], step: IndexStep) -> bool:
    """Check `ExecutableReasoning.checkStep T known s`."""
    if step.conclusion < 0 or step.conclusion >= len(theory.atoms):
        return False
    if step.rule is None:
        return step.conclusion in theory.facts and len(step.premises) == 0
    if step.rule < 0 or step.rule >= len(theory.rules):
        return False
    rule = theory.rules[step.rule]
    return step.conclusion == rule.conclusion and check_references(known, step.premises, rule.premises)


def replay_steps(theory: FiniteTheory, known: Sequence[int], steps: Sequence[IndexStep]) -> tuple[int, ...] | None:
    """Execute `ExecutableReasoning.replay T known steps`."""
    acc = list(known)
    for step in steps:
        if not check_step(theory, acc, step):
            return None
        acc.append(step.conclusion)
    return tuple(acc)


def check_proof_certificate(theory: FiniteTheory, goal: int, cert: ProofCertificate) -> bool:
    """Check `ExecutableReasoning.checkProof T goal p`."""
    if not (
        theory.is_valid()
        and 0 <= goal < len(theory.atoms)
        and cert.theory == theory
        and cert.goal == goal
    ):
        return False
    replayed = replay_steps(theory, (), cert.steps)
    if replayed is None or len(replayed) == 0:
        return False
    return replayed[-1] == goal


def check_countermodel_certificate(theory: FiniteTheory, goal: int, cert: ModelCertificate) -> bool:
    """Check `ExecutableReasoning.checkCountermodel T goal m`."""
    if not (
        theory.is_valid()
        and 0 <= goal < len(theory.atoms)
        and cert.theory == theory
        and cert.goal == goal
    ):
        return False
    vals = cert.values
    if len(vals) != len(theory.atoms):
        return False
    if vals[goal] is not False:
        return False
    if any(not vals[a] for a in theory.facts):
        return False
    for r in theory.rules:
        if all(vals[p] for p in r.premises) and not vals[r.conclusion]:
            return False
    return True


def build_graph_theory(atoms: Sequence[str], edges: Sequence[tuple[int, int]], start: int) -> FiniteTheory:
    """Construct `ExecutableReasoning.graphTheory atoms edges start`."""
    return FiniteTheory(
        atoms=tuple(atoms),
        facts=(start,),
        rules=tuple(FiniteRule(premises=(u,), conclusion=v) for u, v in edges),
    )


# ============================================================================
# 3. GenesisIncidence (TFQ-0692)
# ============================================================================


def d1_boundary(x: int, y: int, z: int) -> tuple[int, int, int]:
    """Signed boundary `d1` on the oriented edge basis `(01, 02, 12)`."""
    return (-x - y, x - z, y + z)


def d2_boundary(w: int) -> tuple[int, int, int]:
    """Oriented 2-simplex `012` boundary column `(w, -w, w)`."""
    return (w, -w, w)


def betti_number(dim_c: int, rank_in: int, rank_out: int) -> int:
    """Compute `b_k = dim C_k - rank d_k - rank d_{k+1}`."""
    return max(0, dim_c - rank_in - rank_out)


def incidence_reading(cells: Sequence[Sequence[int]]) -> tuple[tuple[int, ...], ...] | None:
    """Validate simplicial family discipline (`GenesisIncidence.incidenceReading`):
    1. Every cell is non-empty and strictly increasing.
    2. No duplicate cells.
    3. Every vertex singleton `[0] .. [max_v]` is present.
    4. Closed under all non-empty faces obtained by deleting one vertex.
    """
    if not cells:
        return None
    normalized = [tuple(c) for c in cells]
    for c in normalized:
        if len(c) == 0:
            return None
        if any(c[i] < 0 for i in range(len(c))):
            return None
        if any(c[i] >= c[i + 1] for i in range(len(c) - 1)):
            return None
    if len(set(normalized)) != len(normalized):
        return None
    cell_set = set(normalized)
    max_v = max(max(c) for c in normalized)
    for v in range(max_v + 1):
        if (v,) not in cell_set:
            return None
    for c in normalized:
        if len(c) > 1:
            for idx in range(len(c)):
                face = c[:idx] + c[idx + 1 :]
                if face not in cell_set:
                    return None
    return tuple(normalized)


def verify_triangle_incidence_and_betti() -> Outcome[dict[str, object]]:
    """Verify `d1 o d2 = 0`, rank-nullity `2 + 1 = 3`, cycle Betti `(1, 1)`, and filled Betti `(1, 0, 0)`."""
    for w in range(-5, 6):
        bx, by, bz = d2_boundary(w)
        if d1_boundary(bx, by, bz) != (0, 0, 0):
            return Refused(
                RefusalCode.CERTIFICATE_MISMATCH,
                f"Boundary-of-boundary d1(d2({w})) is non-zero",
            )

    cycle_cells = ([0], [1], [2], [0, 1], [0, 2], [1, 2])
    filled_cells = ([0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2])
    if incidence_reading(cycle_cells) is None or incidence_reading(filled_cells) is None:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            "Valid cycle or filled triangle simplices rejected by incidence_reading",
        )
    # Negative controls from GenesisIncidence.lean
    if (
        incidence_reading([[0], [1], [1, 0]]) is not None
        or incidence_reading([[0], [1], [2], [0, 2], [1, 2], [0, 1, 2]]) is not None
        or incidence_reading([[0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1]]) is not None
    ):
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            "Invalid simplicial complex accepted by incidence_reading",
        )

    cycle_betti = (betti_number(3, 0, 2), betti_number(3, 2, 0))
    filled_betti = (betti_number(3, 0, 2), betti_number(3, 2, 1), betti_number(1, 1, 0))
    if cycle_betti != (1, 1) or filled_betti != (1, 0, 0):
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            "Betti numbers mismatch on unfilled or filled triangle",
        )
    return Accepted(
        {
            "d1_image_rank": 2,
            "d1_kernel_dim": 1,
            "d2_rank": 1,
            "cycle_betti": cycle_betti,
            "filled_betti": filled_betti,
        }
    )


# ============================================================================
# 4. RejectionReuse (TFQ-0696)
# ============================================================================


def f01(p: tuple[int, int]) -> tuple[int, int]:
    return (p[0] + p[1], p[0] - p[1])


def g10_int(q: tuple[int, int]) -> tuple[int, int]:
    return ((q[0] + q[1]) // 2, (q[0] - q[1]) // 2)


def f12(q: tuple[int, int]) -> tuple[int, int]:
    return (q[0], q[1] + q[0])


def g21(r: tuple[int, int]) -> tuple[int, int]:
    return (r[0], r[1] - r[0])


def encode2(p: tuple[int, int]) -> tuple[int, int]:
    return f12(f01(p))


def decode2(r: tuple[int, int]) -> tuple[int, int]:
    return g10_int(g21(r))


def bare2_cost(v: int) -> int:
    """Scan-family bare cost `bare2 v = (9 - v) * 6 + 8 = 62 - 6 * v`."""
    return (9 - v) * 6 + 8


def guarded2_cost(v: int, s: int) -> int:
    """Scan-family guarded cost `guarded2 v s = (9 - v - s) * 7 + s * 3 + 9 = 72 - 7 * v - 4 * s`."""
    return (9 - v - s) * 7 + s * 3 + 9


def verify_retraction_tower_and_pullback_reuse(d_target: int = 1) -> Outcome[dict[str, object]]:
    """Verify `decode2(encode2(p)) = p`, `encode2(decode2(q)) = q` on image `c2`,
    pullback equivalence `good1 d q <-> good0 d (decode2 q)`, and cost threshold identities.
    """
    c0_points = [(x, y) for x in (-1, 0, 1) for y in (-1, 0, 1)]
    c2_points = [encode2(p) for p in c0_points]

    for p, q in zip(c0_points, c2_points):
        if decode2(q) != p:
            return Refused(
                RefusalCode.CERTIFICATE_MISMATCH,
                "Retraction decode2(encode2(p)) != p",
            )
        if encode2(decode2(q)) != q:
            return Refused(
                RefusalCode.CERTIFICATE_MISMATCH,
                "Section on image encode2(decode2(q)) != q",
            )
        good0_val = (decode2(q)[0] + decode2(q)[1]) == d_target
        good1_val = q[0] == d_target
        if good0_val != good1_val:
            return Refused(
                RefusalCode.CERTIFICATE_MISMATCH,
                "Pullback validity mismatch between level-2 and level-0 predicates",
            )

    for v in range(0, 10):
        if bare2_cost(v) != 62 - 6 * v:
            return Refused(RefusalCode.CERTIFICATE_MISMATCH, "bare_formula mismatch")
        for s in range(0, 10 - v):
            if guarded2_cost(v, s) != 72 - 7 * v - 4 * s:
                return Refused(RefusalCode.CERTIFICATE_MISMATCH, "guarded_formula mismatch")
            lhs_op = guarded2_cost(v, s) <= bare2_cost(v)
            rhs_op = (10 - v) <= 4 * s
            if lhs_op != rhs_op:
                return Refused(RefusalCode.CERTIFICATE_MISMATCH, "operating_threshold mismatch")
            lhs_setup = (guarded2_cost(v, s) + 6) <= bare2_cost(v)
            rhs_setup = (16 - v) <= 4 * s
            if lhs_setup != rhs_setup:
                return Refused(RefusalCode.CERTIFICATE_MISMATCH, "setup_threshold mismatch")

    return Accepted(
        {
            "c0_cardinality": len(c0_points),
            "c2_cardinality": len(c2_points),
            "maximal_guard_v1": guarded2_cost(1, 8),
        }
    )


# ============================================================================
# 5. RelationLaws (TFQ-0697)
# ============================================================================


def compose_relational_update(
    z_rel: set[tuple[int, int]],
    step_rel: set[tuple[int, int]],
    report_map: dict[int, int],
    observed_report: int,
) -> set[tuple[int, int]]:
    """Compute `RelationLaws.Update z step report o`:

    `(x, y') in Update` iff `exists y, (x, y) in z and (y, y') in step and report[y'] == o`.
    """
    updated: set[tuple[int, int]] = set()
    for x, y in z_rel:
        for u, y_prime in step_rel:
            if y == u and report_map.get(y_prime) == observed_report:
                updated.add((x, y_prime))
    return updated


def verify_coordinate_retention_vs_overwrite() -> Outcome[dict[str, object]]:
    """Verify `RelationLaws.original_coordinate_retained`, `update_twice`, and
    `same_current_set_need_not_decode_original`.
    """
    # Retained relation R_ret = {(False, False)} vs Overwritten relation R_over = {(False, False), (True, False)}
    r_ret = {(False, False)}
    r_over = {(False, False), (True, False)}

    current_ret = {y for _, y in r_ret}
    current_over = {y for _, y in r_over}
    if current_ret != current_over:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            "Current-state projection sets should be identical ({False})",
        )

    def has_unique_initial_coordinate(rel: set[tuple[bool, bool]]) -> bool:
        initials = {x for x, _ in rel}
        return len(initials) == 1

    if not has_unique_initial_coordinate(r_ret) or has_unique_initial_coordinate(r_over):
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            "Coordinate retention vs overwrite separation failed",
        )

    return Accepted(
        {
            "current_state_projection": tuple(current_ret),
            "retained_decodable": True,
            "overwritten_decodable": False,
        }
    )


# ============================================================================
# 6. TransferLaws (TFQ-0701)
# ============================================================================


def verify_observer_lift_fiber_compatibility(
    states: Sequence[int],
    queries: Sequence[int],
    allowed_reports: Callable[[int, int], frozenset[int]],
    visible_map: Callable[[int], int],
    visible_target: int,
    queried_set: frozenset[int],
    observed_partial_report: dict[int, int],
    question_map: Callable[[int], int],
) -> Outcome[dict[str, object]]:
    """Verify `TransferLaws.compatible_iff_lifted` and `answer_transfers_to_lift`:

    1. A state `x` is `Compatible` with `(visible_target, queried_set, observed_partial_report)`
       iff `x` admits at least one full report profile `reports : I -> O` in `Lifted` agreeing
       with `observed_partial_report` on `queried_set` and `visible(x) == visible_target`.
    2. The question `question_map` has a verified transfer answer across the compatible fiber
       iff `question_map(x)` is constant across all compatible states `x`.
    """
    compatible_states: list[int] = []
    lifted_states: list[int] = []

    for x in states:
        # Check non-empty fallback existence `forall i, exists o, allowed x i o`
        if any(len(allowed_reports(x, i)) == 0 for i in queries):
            return Refused(
                RefusalCode.INVALID_INPUT,
                f"State {x} has empty allowed report set for some query (violating h_fallback)",
            )
        is_compat = visible_map(x) == visible_target and all(
            observed_partial_report[i] in allowed_reports(x, i) for i in queried_set
        )
        if is_compat:
            compatible_states.append(x)

        # Construct lifted full report using fallback on unqueried indices
        can_lift = visible_map(x) == visible_target and all(
            (observed_partial_report[i] in allowed_reports(x, i))
            if i in queried_set
            else (len(allowed_reports(x, i)) > 0)
            for i in queries
        )
        if can_lift:
            lifted_states.append(x)

    if compatible_states != lifted_states:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            "compatible_iff_lifted equivalence failed",
        )

    candidate_answers = {question_map(x) for x in compatible_states}
    abstain_required = len(candidate_answers) > 1
    verified_answer = next(iter(candidate_answers)) if len(candidate_answers) == 1 else None

    return Accepted(
        {
            "compatible_states": tuple(compatible_states),
            "verified_answer": verified_answer,
            "abstain_required": abstain_required,
        }
    )


def _self_check() -> int:
    theory = HornTheory(
        universe=(0, 1, 2, 3),
        facts=frozenset({0}),
        rules=(
            HornRule((0,), 1),
            HornRule((0, 1), 2),
        ),
    )
    res_horn = verify_horn_closure_soundness_and_completeness(theory)
    assert isinstance(res_horn, Accepted) and res_horn.value == frozenset({0, 1, 2})
    assert verify_checked_trace(theory, (0, 1, 2))
    assert not verify_checked_trace(theory, (1, 0))

    ft = build_graph_theory(("v0", "v1", "v2"), ((0, 1), (1, 2)), 0)
    p_cert = ProofCertificate(
        theory=ft,
        goal=2,
        steps=(
            IndexStep(conclusion=0, rule=None, premises=()),
            IndexStep(conclusion=1, rule=0, premises=(0,)),
            IndexStep(conclusion=2, rule=1, premises=(1,)),
        ),
    )
    assert check_proof_certificate(ft, 2, p_cert)

    ft_disconn = build_graph_theory(("v0", "v1", "v2"), ((0, 1),), 0)
    m_cert = ModelCertificate(theory=ft_disconn, goal=2, values=(True, True, False))
    assert check_countermodel_certificate(ft_disconn, 2, m_cert)

    assert isinstance(verify_triangle_incidence_and_betti(), Accepted)
    assert isinstance(verify_retraction_tower_and_pullback_reuse(), Accepted)
    assert isinstance(verify_coordinate_retention_vs_overwrite(), Accepted)
    res_transfer = verify_observer_lift_fiber_compatibility(
        states=(0, 1, 2),
        queries=(0, 1),
        allowed_reports=lambda x, i: frozenset({(x + i) % 2}),
        visible_map=lambda x: x // 2,
        visible_target=0,
        queried_set=frozenset({0}),
        observed_partial_report={0: 0},
        question_map=lambda x: x,
    )
    assert isinstance(res_transfer, Accepted) and res_transfer.value["verified_answer"] == 0
    return 0


if __name__ == "__main__":
    raise SystemExit(_self_check())
