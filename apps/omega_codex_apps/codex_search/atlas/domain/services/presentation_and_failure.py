"""Pure domain services for G2 Presentation Transitions, Holonomy, Extension Judgments, and Productive Failure (T3 & T8).

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Any, Callable, Mapping, Sequence

from ..rop import AtlasErrorCode, Err, Ok, Refusal, Result

VALID_NECESSITY_STATUSES = frozenset({"ESTABLISHED", "UNRESOLVED", "REFUTED", "NOT_CLAIMED"})
VALID_TRANSPORT_KINDS = frozenset(
    {
        "reciprocal_transport",
        "gauge_regauging",
        "quotient",
        "cell_attachment",
        "extension",
        "presentation_iso",
    }
)


@dataclass(frozen=True)
class NecessityProposition:
    """Quantified necessity statement over a declared comparison class."""

    comparison_class: str
    property_name: str
    status: str = "UNRESOLVED"
    witnessed_successful_members: tuple[str, ...] = ()


@dataclass(frozen=True)
class UniquenessClaim:
    """Explicit uniqueness proposition kept distinct from old-readout recovery."""

    claimed: bool = False
    equivalence_relation: str = ""
    known_distinct_extensions: tuple[str, ...] = ()
    equivalence_witness_id: str = ""


@dataclass(frozen=True)
class ChoiceRecord:
    """Actual representative selection and alternatives (independent of necessity/debt)."""

    chosen_id: str
    alternatives: tuple[str, ...] = ()
    rationale: str = ""


@dataclass(frozen=True)
class NecessityChoiceDebtJudgment:
    """Independent tracking of necessity, uniqueness, representative choice, and owed debt."""

    necessity: NecessityProposition
    uniqueness: UniquenessClaim
    choice: ChoiceRecord
    debt_obligations: tuple[str, ...] = ()


@dataclass(frozen=True)
class PresentationTransition:
    """10-field presentation transition record P0 -> P1 per DAG v2 specification."""

    transition_id: str
    from_presentation_id: str
    to_presentation_id: str
    transport_kind: str
    original_obstruction: str
    operations_tried: tuple[str, ...]
    successor_construction: str
    preserved_content: tuple[str, ...]
    lost_content: tuple[str, ...]
    added_expressibility: tuple[str, ...]
    new_terms: tuple[str, ...]
    necessity_choice_debt: NecessityChoiceDebtJudgment
    competitors: tuple[str, ...]
    distinguishing_test: str
    source_edition: str = ""
    authority_effect: str = "None"


def validate_extension_judgment(
    judgment: NecessityChoiceDebtJudgment,
) -> Result[NecessityChoiceDebtJudgment, Refusal]:
    """Validate necessity, uniqueness, choice, and debt independently.

    - Rejects vacuous necessity (ESTABLISHED necessity with zero witnessed successful members).
    - Rejects unjustified uniqueness (claimed uniqueness when two distinct extensions exist
      or when no equivalence witness backs the claim beyond mere old-readout recovery).
    - Permits necessity, choice, and debt obligations to coexist independently.
    """
    nec = judgment.necessity
    if nec.status not in VALID_NECESSITY_STATUSES:
        return Err(
            Refusal(
                AtlasErrorCode.VALIDATION_ERROR,
                f"Invalid necessity status {nec.status!r}; expected one of {sorted(VALID_NECESSITY_STATUSES)}.",
            )
        )
    if not nec.comparison_class.strip() or not nec.property_name.strip():
        return Err(
            Refusal(
                AtlasErrorCode.VALIDATION_ERROR,
                "Necessity proposition requires non-empty comparison_class and property_name.",
            )
        )
    if nec.status == "ESTABLISHED" and not [m for m in nec.witnessed_successful_members if m.strip()]:
        return Err(
            Refusal(
                AtlasErrorCode.VALIDATION_ERROR,
                "Vacuous necessity rejected: ESTABLISHED necessity requires at least one witnessed successful member in comparison_class.",
            )
        )

    uniq = judgment.uniqueness
    if uniq.claimed:
        distinct = tuple(dict.fromkeys(x.strip() for x in uniq.known_distinct_extensions if x.strip()))
        if len(distinct) >= 2:
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    f"Unjustified uniqueness rejected: multiple distinct successful extensions exist ({distinct}).",
                )
            )
        if not uniq.equivalence_relation.strip() or not uniq.equivalence_witness_id.strip():
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    "Unjustified uniqueness rejected: old-readout recovery alone does not establish uniqueness without an equivalence relation and witness.",
                )
            )

    if not judgment.choice.chosen_id.strip():
        return Err(
            Refusal(
                AtlasErrorCode.VALIDATION_ERROR,
                "ChoiceRecord requires a non-empty chosen_id (or explicit 'UNRESOLVED').",
            )
        )
    return Ok(judgment)


def validate_presentation_transition(
    transition: PresentationTransition,
) -> Result[PresentationTransition, Refusal]:
    """Validate all 10 required fields and independent extension judgments on P0 -> P1."""
    if transition.authority_effect != "None":
        return Err(
            Refusal(
                AtlasErrorCode.VALIDATION_ERROR,
                f"PresentationTransition must declare authority_effect='None', got {transition.authority_effect!r}.",
            )
        )
    if not transition.transition_id.strip():
        return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "transition_id cannot be empty."))
    if not transition.from_presentation_id.strip() or not transition.to_presentation_id.strip():
        return Err(
            Refusal(
                AtlasErrorCode.VALIDATION_ERROR,
                "from_presentation_id and to_presentation_id are required.",
            )
        )
    if transition.transport_kind not in VALID_TRANSPORT_KINDS:
        return Err(
            Refusal(
                AtlasErrorCode.VALIDATION_ERROR,
                f"Unsupported transport_kind {transition.transport_kind!r}.",
            )
        )

    scalar_fields = (
        ("original_obstruction", transition.original_obstruction),
        ("successor_construction", transition.successor_construction),
        ("distinguishing_test", transition.distinguishing_test),
    )
    for fname, val in scalar_fields:
        if not val.strip():
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    f"PresentationTransition.{fname} cannot be empty (use explicit 'UNRESOLVED' if pending).",
                )
            )

    seq_fields = (
        ("operations_tried", transition.operations_tried),
        ("preserved_content", transition.preserved_content),
        ("lost_content", transition.lost_content),
        ("added_expressibility", transition.added_expressibility),
        ("new_terms", transition.new_terms),
        ("competitors", transition.competitors),
    )
    for fname, seq in seq_fields:
        if not seq or not any(str(item).strip() for item in seq):
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    f"PresentationTransition.{fname} must contain at least one entry (or explicit 'UNRESOLVED').",
                )
            )

    judg_res = validate_extension_judgment(transition.necessity_choice_debt)
    if judg_res.is_err:
        return Err(judg_res.unwrap_err())
    return Ok(transition)


@dataclass(frozen=True)
class PresentationRecord:
    """Explicit presentation family carrier and named readouts."""

    presentation_id: str
    family: str
    carrier_states: tuple[str, ...]
    readouts: dict[str, dict[str, str]]
    terms: tuple[str, ...] = ()


@dataclass(frozen=True)
class TransportMorphism:
    """Witnessed presentation transport kept strictly separate from derivational edges."""

    morphism_id: str
    from_presentation: str
    to_presentation: str
    state_map: dict[str, str]
    preserved_readouts: tuple[str, ...]
    lost_readouts: tuple[str, ...]
    terms: tuple[str, ...]
    witness_id: str
    is_derivation_edge: bool = False


@dataclass(frozen=True)
class HolonomyReport:
    """Observable holonomy around a composed transport loop without creating a derivation cycle."""

    loop_morphism_ids: tuple[str, ...]
    start_presentation_id: str
    is_trivial_holonomy: bool
    fixed_points: tuple[str, ...]
    displaced_pairs: tuple[tuple[str, str], ...]
    preserved_readouts: tuple[str, ...]
    broken_readouts: tuple[str, ...]
    derivation_graph_acyclic: bool


def _is_dag_acyclic(edges: Sequence[tuple[str, str]]) -> bool:
    nodes: set[str] = set()
    adj: dict[str, list[str]] = {}
    indegree: dict[str, int] = {}
    for src, dst in edges:
        nodes.add(src)
        nodes.add(dst)
        adj.setdefault(src, []).append(dst)
        indegree.setdefault(src, 0)
        indegree[dst] = indegree.get(dst, 0) + 1
    ready = sorted(n for n in nodes if indegree.get(n, 0) == 0)
    visited = 0
    while ready:
        cur = ready.pop(0)
        visited += 1
        for nxt in adj.get(cur, ()):
            indegree[nxt] -= 1
            if indegree[nxt] == 0:
                ready.append(nxt)
    return visited == len(nodes)


def evaluate_reciprocal_transport_and_holonomy(
    *,
    presentations: Mapping[str, PresentationRecord],
    derivation_edges: Sequence[tuple[str, str]],
    transport_morphisms: Mapping[str, TransportMorphism],
    loop_morphism_ids: Sequence[str],
) -> Result[HolonomyReport, Refusal]:
    """Compose witnessed transport morphisms around a loop and measure observable holonomy.

    Reciprocal transport (P0 -> P1 and P1 -> P0) is a non-derivational relation and never
    injects cycles into the derivational DAG projection.
    """
    if not _is_dag_acyclic(derivation_edges):
        return Err(
            Refusal(
                AtlasErrorCode.VALIDATION_ERROR,
                "Derivational projection contains a cycle; transport cannot mask a derivation cycle.",
            )
        )
    if not loop_morphism_ids:
        return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "loop_morphism_ids cannot be empty."))

    chain: list[TransportMorphism] = []
    for mid in loop_morphism_ids:
        morph = transport_morphisms.get(mid)
        if morph is None:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Unknown transport morphism: {mid!r}."))
        if morph.is_derivation_edge:
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    f"Transport morphism {mid!r} cannot be flagged as a deductive derivation edge.",
                )
            )
        if not morph.witness_id.strip():
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    f"Transport morphism {mid!r} lacks a required witness_id.",
                )
            )
        if morph.from_presentation not in presentations or morph.to_presentation not in presentations:
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    f"Transport morphism {mid!r} references an unregistered presentation.",
                )
            )
        chain.append(morph)

    for prev, nxt in zip(chain, chain[1:]):
        if prev.to_presentation != nxt.from_presentation:
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    f"Non-composable transport endpoints: {prev.morphism_id} ends at {prev.to_presentation}, "
                    f"but {nxt.morphism_id} starts at {nxt.from_presentation}.",
                )
            )

    start_pid = chain[0].from_presentation
    if chain[-1].to_presentation != start_pid:
        return Err(
            Refusal(
                AtlasErrorCode.VALIDATION_ERROR,
                f"Transport chain does not close a loop at {start_pid} (ends at {chain[-1].to_presentation}).",
            )
        )

    start_pres = presentations[start_pid]
    if not start_pres.carrier_states:
        return Err(
            Refusal(
                AtlasErrorCode.VALIDATION_ERROR,
                f"Presentation {start_pid!r} has an empty carrier_states set.",
            )
        )

    for morph in chain:
        from_pres = presentations[morph.from_presentation]
        to_pres = presentations[morph.to_presentation]
        if not from_pres.carrier_states or not to_pres.carrier_states:
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    f"Transport morphism {morph.morphism_id!r} references a presentation with empty carrier_states.",
                )
            )
        to_carrier_set = set(to_pres.carrier_states)
        for s in from_pres.carrier_states:
            if s not in morph.state_map:
                return Err(
                    Refusal(
                        AtlasErrorCode.VALIDATION_ERROR,
                        f"Transport morphism {morph.morphism_id} is undefined on carrier state {s!r}.",
                    )
                )
            mapped = morph.state_map[s]
            if mapped not in to_carrier_set:
                return Err(
                    Refusal(
                        AtlasErrorCode.VALIDATION_ERROR,
                        f"Transport morphism {morph.morphism_id} maps {s!r} to {mapped!r}, "
                        f"which is not in {morph.to_presentation}.carrier_states.",
                    )
                )
        for rname in morph.preserved_readouts:
            from_tbl = from_pres.readouts.get(rname)
            to_tbl = to_pres.readouts.get(rname)
            if from_tbl is None or to_tbl is None:
                return Err(
                    Refusal(
                        AtlasErrorCode.VALIDATION_ERROR,
                        f"Transport morphism {morph.morphism_id} claims preserved readout {rname!r} "
                        f"that is missing from {morph.from_presentation} or {morph.to_presentation}.",
                    )
                )
            for s in from_pres.carrier_states:
                mapped = morph.state_map[s]
                if from_tbl.get(s) != to_tbl.get(mapped):
                    return Err(
                        Refusal(
                            AtlasErrorCode.VALIDATION_ERROR,
                            f"Transport morphism {morph.morphism_id} falsely claims preserved readout {rname!r}: "
                            f"state {s!r} has {from_tbl.get(s)!r} != mapped {mapped!r} ({to_tbl.get(mapped)!r}).",
                        )
                    )

    loop_map: dict[str, str] = {}
    for state in start_pres.carrier_states:
        cur_state = state
        for morph in chain:
            cur_state = morph.state_map[cur_state]
        loop_map[state] = cur_state

    fixed = tuple(s for s in start_pres.carrier_states if loop_map[s] == s)
    displaced = tuple((s, loop_map[s]) for s in start_pres.carrier_states if loop_map[s] != s)

    preserved_r: list[str] = []
    broken_r: list[str] = []
    for rname, table in sorted(start_pres.readouts.items()):
        if all(table.get(s) == table.get(loop_map[s]) for s in start_pres.carrier_states):
            preserved_r.append(rname)
        else:
            broken_r.append(rname)

    return Ok(
        HolonomyReport(
            loop_morphism_ids=tuple(loop_morphism_ids),
            start_presentation_id=start_pid,
            is_trivial_holonomy=len(displaced) == 0,
            fixed_points=fixed,
            displaced_pairs=displaced,
            preserved_readouts=tuple(preserved_r),
            broken_readouts=tuple(broken_r),
            derivation_graph_acyclic=True,
        )
    )


class FailureOutcomeKind(str, Enum):
    """T8: Four strictly separated failure/non-support outcomes."""

    OPERATIONAL_MALFORMED_DIGEST = "OPERATIONAL_MALFORMED_DIGEST"
    MISSING_ROUTE_UNSUPPORTED = "MISSING_ROUTE_UNSUPPORTED"
    EXHAUSTED_FINITE_SEARCH = "EXHAUSTED_FINITE_SEARCH"
    VALID_MATHEMATICAL_COUNTEREXAMPLE = "VALID_MATHEMATICAL_COUNTEREXAMPLE"


@dataclass(frozen=True)
class FailureDiagnosis:
    """Structured T8 failure classification preserving target, terms, and scope."""

    outcome_kind: FailureOutcomeKind
    target_id: str
    failed_inference: str
    terms: tuple[str, ...]
    detail: str
    witness: dict[str, Any] | None = None
    search_bound: dict[str, int] | None = None
    is_refutation: bool = False
    is_operational_error: bool = False


def classify_failure_outcome(
    *,
    target_id: str,
    failed_inference: str,
    terms: Sequence[str],
    digest_valid: bool = True,
    route_present: bool = True,
    search_exhausted: bool = False,
    search_bound: Mapping[str, int] | None = None,
    counterexample_witness: Mapping[str, Any] | None = None,
    counterexample_reproduced: bool = False,
) -> FailureDiagnosis:
    """Classify a failure without conflating operational errors, missing routes, exhaustion, and refutations."""
    norm_terms = tuple(str(t).strip() for t in terms if str(t).strip())
    if not digest_valid:
        return FailureDiagnosis(
            outcome_kind=FailureOutcomeKind.OPERATIONAL_MALFORMED_DIGEST,
            target_id=target_id,
            failed_inference=failed_inference,
            terms=norm_terms,
            detail="Operational artifact digest/custody defect; does not refute the mathematical proposition.",
            is_refutation=False,
            is_operational_error=True,
        )
    if counterexample_witness is not None and counterexample_reproduced:
        return FailureDiagnosis(
            outcome_kind=FailureOutcomeKind.VALID_MATHEMATICAL_COUNTEREXAMPLE,
            target_id=target_id,
            failed_inference=failed_inference,
            terms=norm_terms,
            detail="Reproduced mathematical counterexample obstructing the declared inference on its terms.",
            witness=dict(counterexample_witness),
            is_refutation=True,
            is_operational_error=False,
        )
    if not route_present:
        return FailureDiagnosis(
            outcome_kind=FailureOutcomeKind.MISSING_ROUTE_UNSUPPORTED,
            target_id=target_id,
            failed_inference=failed_inference,
            terms=norm_terms,
            detail="No applicable reviewed route exists in this snapshot; support is unknown, not refuted.",
            is_refutation=False,
            is_operational_error=False,
        )
    if search_exhausted:
        return FailureDiagnosis(
            outcome_kind=FailureOutcomeKind.EXHAUSTED_FINITE_SEARCH,
            target_id=target_id,
            failed_inference=failed_inference,
            terms=norm_terms,
            detail="Finite search budget exhausted without witness; remains unresolved within declared bounds.",
            search_bound=dict(search_bound) if search_bound else None,
            is_refutation=False,
            is_operational_error=False,
        )
    return FailureDiagnosis(
        outcome_kind=FailureOutcomeKind.MISSING_ROUTE_UNSUPPORTED,
        target_id=target_id,
        failed_inference=failed_inference,
        terms=norm_terms,
        detail="Unreproduced candidate witness; treated as unsupported until reproduced.",
        is_refutation=False,
        is_operational_error=False,
    )


@dataclass(frozen=True)
class JointRealizationReport:
    """Result of testing whether individually/pairwise satisfiable constraints admit a joint presentation."""

    variables: tuple[str, ...]
    constraint_names: tuple[str, ...]
    individual_witnesses: dict[str, dict[str, int]]
    pairwise_witnesses: dict[tuple[str, str], dict[str, int]]
    joint_solutions: tuple[dict[str, int], ...]
    individually_all_satisfiable: bool
    pairwise_all_satisfiable: bool
    jointly_realizable: bool
    obstruction_kind: str


def _cartesian_power(domain: Sequence[int], repeat: int) -> list[tuple[int, ...]]:
    rows: list[tuple[int, ...]] = [()]
    for _ in range(repeat):
        rows = [prefix + (val,) for prefix in rows for val in domain]
    return rows


def check_finite_constraint_joint_realization(
    *,
    variables: Sequence[str],
    domain: Sequence[int],
    constraints: Mapping[str, Callable[[Mapping[str, int]], bool]],
) -> JointRealizationReport:
    """Exhaustively evaluate single, pairwise, and joint satisfiability over a finite carrier."""
    vars_t = tuple(variables)
    names_t = tuple(constraints.keys())
    all_assignments = [
        dict(zip(vars_t, vals))
        for vals in _cartesian_power(domain, len(vars_t))
    ]

    indiv: dict[str, dict[str, int]] = {}
    for cname in names_t:
        pred = constraints[cname]
        for asgn in all_assignments:
            if pred(asgn):
                indiv[cname] = dict(asgn)
                break

    pair_wits: dict[tuple[str, str], dict[str, int]] = {}
    for idx, c1 in enumerate(names_t):
        for c2 in names_t[idx + 1 :]:
            p1, p2 = constraints[c1], constraints[c2]
            for asgn in all_assignments:
                if p1(asgn) and p2(asgn):
                    pair_wits[(c1, c2)] = dict(asgn)
                    break

    joint = tuple(
        dict(asgn)
        for asgn in all_assignments
        if all(constraints[cname](asgn) for cname in names_t)
    )
    indiv_ok = len(indiv) == len(names_t)
    pair_ok = len(pair_wits) == (len(names_t) * (len(names_t) - 1)) // 2
    joint_ok = len(joint) > 0
    if joint_ok:
        obs = "JOINTLY_REALIZABLE"
    elif pair_ok and indiv_ok:
        obs = "LOCAL_PAIRWISE_GLOBAL_FRUSTRATION"
    elif indiv_ok:
        obs = "PAIRWISE_INCOMPATIBLE"
    else:
        obs = "INDIVIDUALLY_UNSATISFIABLE"

    return JointRealizationReport(
        variables=vars_t,
        constraint_names=names_t,
        individual_witnesses=indiv,
        pairwise_witnesses=pair_wits,
        joint_solutions=joint,
        individually_all_satisfiable=indiv_ok,
        pairwise_all_satisfiable=pair_ok,
        jointly_realizable=joint_ok,
        obstruction_kind=obs,
    )


def check_boolean_parity_triangle() -> JointRealizationReport:
    """Canonical T8 / DER-52 Boolean parity triangle: x0=x1, x1=x2, x2!=x0 over {0,1}^3."""
    return check_finite_constraint_joint_realization(
        variables=("x0", "x1", "x2"),
        domain=(0, 1),
        constraints={
            "c01_eq": lambda a: a["x0"] == a["x1"],
            "c12_eq": lambda a: a["x1"] == a["x2"],
            "c20_neq": lambda a: a["x2"] != a["x0"],
        },
    )


@dataclass(frozen=True)
class RelaxationRepairOption:
    """Candidate single-constraint relaxation explicitly recording the lost constraint."""

    removed_constraint: str
    retained_constraints: tuple[str, ...]
    satisfying_assignments: tuple[dict[str, int], ...]
    restores_joint_realization: bool


def evaluate_constraint_relaxations(
    *,
    variables: Sequence[str],
    domain: Sequence[int],
    constraints: Mapping[str, Callable[[Mapping[str, int]], bool]],
) -> tuple[RelaxationRepairOption, ...]:
    """Enumerate single-constraint relaxations and record each removed constraint honestly."""
    names = tuple(constraints.keys())
    options: list[RelaxationRepairOption] = []
    for drop_name in names:
        retained = {k: v for k, v in constraints.items() if k != drop_name}
        rep = check_finite_constraint_joint_realization(
            variables=variables,
            domain=domain,
            constraints=retained,
        )
        options.append(
            RelaxationRepairOption(
                removed_constraint=drop_name,
                retained_constraints=tuple(retained.keys()),
                satisfying_assignments=rep.joint_solutions,
                restores_joint_realization=rep.jointly_realizable,
            )
        )
    return tuple(options)


@dataclass(frozen=True)
class ProbeSeparationResult:
    """Result of searching a finite probe library for a separator between two states."""

    pair: tuple[str, str]
    separated: bool
    separating_probe_id: str | None
    probes_checked: int
    outcome_kind: FailureOutcomeKind | None
    detail: str


def evaluate_probe_separator(
    *,
    state_a: str,
    state_b: str,
    probe_library: Mapping[str, Mapping[str, Any]],
) -> ProbeSeparationResult:
    """Search a declared finite probe library; report EXHAUSTED_FINITE_SEARCH if no probe separates."""
    if state_a == state_b:
        return ProbeSeparationResult(
            pair=(state_a, state_b),
            separated=False,
            separating_probe_id=None,
            probes_checked=0,
            outcome_kind=None,
            detail=f"Identical state {state_a!r} cannot be separated from itself by any probe.",
        )
    checked = 0
    for pid in sorted(probe_library.keys()):
        checked += 1
        table = probe_library[pid]
        if state_a in table and state_b in table and table[state_a] != table[state_b]:
            return ProbeSeparationResult(
                pair=(state_a, state_b),
                separated=True,
                separating_probe_id=pid,
                probes_checked=checked,
                outcome_kind=None,
                detail=f"Probe {pid!r} separates {state_a!r} ({table[state_a]!r}) from {state_b!r} ({table[state_b]!r}).",
            )
    return ProbeSeparationResult(
        pair=(state_a, state_b),
        separated=False,
        separating_probe_id=None,
        probes_checked=checked,
        outcome_kind=FailureOutcomeKind.EXHAUSTED_FINITE_SEARCH,
        detail=(
            f"Checked {checked} finite probe(s); none separates {state_a!r} and {state_b!r}. "
            "Remains unresolved under this probe grammar (not a proof of indistinguishability)."
        ),
    )


__all__ = [
    "ChoiceRecord",
    "FailureDiagnosis",
    "FailureOutcomeKind",
    "HolonomyReport",
    "JointRealizationReport",
    "NecessityChoiceDebtJudgment",
    "NecessityProposition",
    "PresentationRecord",
    "PresentationTransition",
    "ProbeSeparationResult",
    "RelaxationRepairOption",
    "TransportMorphism",
    "UniquenessClaim",
    "VALID_NECESSITY_STATUSES",
    "VALID_TRANSPORT_KINDS",
    "check_boolean_parity_triangle",
    "check_finite_constraint_joint_realization",
    "classify_failure_outcome",
    "evaluate_constraint_relaxations",
    "evaluate_probe_separator",
    "evaluate_reciprocal_transport_and_holonomy",
    "validate_extension_judgment",
    "validate_presentation_transition",
]
