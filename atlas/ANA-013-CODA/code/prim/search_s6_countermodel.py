"""Finite Countermodel Search Engine for Initiality-to-Reflection (S6 / PL-000-1).

Searches for finite countermodels to Lemma S6 (Initiality of Minimal Constructor
Increments) on small contextual systems / relations.

Let S = (V, C, rho, p) be a finite raw contextual system with states V, contexts C,
action family rho: C -> End(V), and profile map p: V -> R.
A critical context witness is w = (x, y, c) such that p(x) = p(y) but
p(rho(c)x) != p(rho(c)y).
A system is congruence-complete if it has no critical context witnesses.

A licensed lift increment eta: S -> S' resolving w must be a morphism in Raw^adm
satisfying congruence preservation and action intertwining.
The minimal increment eta is selected under a declared well-founded linear order
on increment certificates.

For S6 to hold, for every morphism f: S -> I(M) into a congruence-complete system M,
there must exist a UNIQUE morphism f_bar: S' -> M such that f_bar o eta = f.
A countermodel is an instance where f_bar fails to exist (factorization failure)
or is not unique (branching failure).
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass
from typing import NamedTuple


class ContextWitness(NamedTuple):
    """Critical context witness (x, y, c) where x ~ y but rho(c)x !~ rho(c)y."""
    x: int
    y: int
    context: str


@dataclass(frozen=True)
class ContextualSystem:
    """Finite raw contextual system S = (V, C, rho, p).

    V = {0, ..., n-1}
    contexts = tuple of context names
    actions = map from context name to tuple of length n (the endomorphism image)
    profile = tuple of length n (profile value in R for each vertex)
    """
    vertices: tuple[int, ...]
    contexts: tuple[str, ...]
    actions: dict[str, tuple[int, ...]]
    profile: tuple[int, ...]

    def __post_init__(self) -> None:
        n = len(self.vertices)
        if len(self.profile) != n:
            raise ValueError("Profile length must equal vertex count")
        for c in self.contexts:
            if c not in self.actions:
                raise ValueError(f"Missing action for context {c}")
            if len(self.actions[c]) != n:
                raise ValueError(f"Action length for {c} must equal vertex count")

    @property
    def num_vertices(self) -> int:
        return len(self.vertices)

    @property
    def num_reports(self) -> int:
        return len(set(self.profile))

    def find_witnesses(self) -> list[ContextWitness]:
        """Find all critical context witnesses (x, y, c) with x < y."""
        witnesses: list[ContextWitness] = []
        n = self.num_vertices
        for x in range(n):
            for y in range(x + 1, n):
                if self.profile[x] == self.profile[y]:
                    for c in self.contexts:
                        act = self.actions[c]
                        if self.profile[act[x]] != self.profile[act[y]]:
                            witnesses.append(ContextWitness(x, y, c))
        return witnesses

    def is_congruence_complete(self) -> bool:
        """A system is congruence-complete if it admits 0 context witnesses."""
        return len(self.find_witnesses()) == 0


def find_morphisms(
    source: ContextualSystem,
    target: ContextualSystem,
) -> list[tuple[int, ...]]:
    """Enumerate all morphisms f: source -> target in Raw^adm.

    A morphism in Raw^adm is a vertex map f: V_s -> V_t such that:
    1. Congruence preservation: p_s(x) == p_s(y) ==> p_t(f(x)) == p_t(f(y))
    2. Action equivariance: f(rho_s(c)(v)) == rho_t(c)(f(v)) for all c in C, v in V_s
    """
    n_s = source.num_vertices
    n_t = target.num_vertices
    valid_morphisms: list[tuple[int, ...]] = []

    for mapping in itertools.product(range(n_t), repeat=n_s):
        # 1. Congruence preservation
        congruence_ok = True
        for x in range(n_s):
            for y in range(x + 1, n_s):
                if source.profile[x] == source.profile[y]:
                    if target.profile[mapping[x]] != target.profile[mapping[y]]:
                        congruence_ok = False
                        break
            if not congruence_ok:
                break
        if not congruence_ok:
            continue

        # 2. Action equivariance
        equivariance = True
        for c in source.contexts:
            if c not in target.contexts:
                equivariance = False
                break
            act_s = source.actions[c]
            act_t = target.actions[c]
            for v_s in range(n_s):
                if mapping[act_s[v_s]] != act_t[mapping[v_s]]:
                    equivariance = False
                    break
            if not equivariance:
                break
        if equivariance:
            valid_morphisms.append(mapping)

    return valid_morphisms


@dataclass(frozen=True)
class CandidateIncrement:
    """A candidate lift increment resolving a witness w."""
    increment_type: str  # "TypeA_ProfileRefinement" or "TypeB_ActionIdentification"
    target_system: ContextualSystem
    eta: tuple[int, ...]  # morphism S -> S'
    cost: tuple[int, int, int]  # (delta_V, delta_R, tie_breaker)


def generate_candidate_increments(
    system: ContextualSystem,
    witness: ContextWitness,
) -> list[CandidateIncrement]:
    """Generate admissible increments resolving the designated witness w = (x, y, c)."""
    candidates: list[CandidateIncrement] = []
    n = system.num_vertices
    x, y, c = witness.x, witness.y, witness.context

    # Type A: Profile refinement (distinguish x and y by giving y a new report)
    # delta_V = 0, delta_R = +1
    new_report = max(system.profile) + 1
    new_profile = list(system.profile)
    new_profile[y] = new_report
    sys_type_a = ContextualSystem(
        vertices=system.vertices,
        contexts=system.contexts,
        actions=dict(system.actions),
        profile=tuple(new_profile),
    )
    eta_a = tuple(range(n))
    candidates.append(
        CandidateIncrement(
            increment_type="TypeA_ProfileRefinement",
            target_system=sys_type_a,
            eta=eta_a,
            cost=(0, 1, 0),
        )
    )

    # Type B: Action identification (merge actions on rho(c)x and rho(c)y)
    # Redirect rho(c)y to rho(c)x
    act_c = list(system.actions[c])
    act_c[y] = act_c[x]
    new_actions = dict(system.actions)
    new_actions[c] = tuple(act_c)
    sys_type_b = ContextualSystem(
        vertices=system.vertices,
        contexts=system.contexts,
        actions=new_actions,
        profile=system.profile,
    )
    eta_b = tuple(range(n))
    candidates.append(
        CandidateIncrement(
            increment_type="TypeB_ActionIdentification",
            target_system=sys_type_b,
            eta=eta_b,
            cost=(0, 0, 1),
        )
    )

    # Order candidates by declared linear cost order
    candidates.sort(key=lambda inc: inc.cost)
    return candidates


@dataclass(frozen=True)
class SearchResult:
    """Results of finite countermodel search for S6 initiality."""
    num_systems_checked: int
    num_witnesses_analyzed: int
    num_valid_increments: int
    num_morphisms_tested: int
    countermodels_found: int
    countermodel_details: list[str]
    status: str


def search_s6_countermodels(
    max_vertices: int = 3,
    contexts: tuple[str, ...] = ("c_A", "c_B"),
    permutations_only: bool = True,
    sample_limit: int | None = None,
) -> SearchResult:
    """Exhaustively search for finite countermodels to Lemma S6 on small systems.

    Tests whether for every contextual system S, witness w, certified minimal increment eta: S -> S',
    and complete model M with morphism f: S -> M, there exists a unique f_bar: S' -> M
    factoring f through eta.
    """
    systems_checked = 0
    witnesses_analyzed = 0
    valid_increments_count = 0
    morphisms_tested = 0
    countermodels: list[str] = []

    vertices = tuple(range(max_vertices))
    n = len(vertices)

    # All non-trivial profile maps V -> {0, 1}
    all_profiles = [
        p for p in itertools.product((0, 1), repeat=n)
        if len(set(p)) > 1
    ]

    # Context actions: permutations or full endomorphisms
    if permutations_only:
        all_actions = list(itertools.permutations(vertices))
    else:
        all_actions = list(itertools.product(vertices, repeat=n))

    all_actions_comb = list(
        itertools.product(all_actions, repeat=len(contexts))
    )

    if sample_limit is not None and len(all_actions_comb) > sample_limit:
        all_actions_comb = all_actions_comb[:sample_limit]

    complete_models: list[ContextualSystem] = []
    raw_systems: list[ContextualSystem] = []

    for prof in all_profiles:
        for act_tuple in all_actions_comb:
            act_dict = {c: act_tuple[i] for i, c in enumerate(contexts)}
            sys = ContextualSystem(
                vertices=vertices,
                contexts=contexts,
                actions=act_dict,
                profile=prof,
            )
            systems_checked += 1
            if sys.is_congruence_complete():
                complete_models.append(sys)
            else:
                raw_systems.append(sys)

    for S in raw_systems:
        wits = S.find_witnesses()
        if not wits:
            continue

        w = wits[0]
        witnesses_analyzed += 1

        cand_increments = generate_candidate_increments(S, w)
        # Precondition check: eta must be a licensed morphism in Raw^adm (preserving congruence and intertwining actions)
        valid_increments = [
            inc for inc in cand_increments
            if inc.eta in find_morphisms(S, inc.target_system)
        ]
        if not valid_increments:
            continue
        valid_increments_count += len(valid_increments)
        min_inc = valid_increments[0]
        S_prime = min_inc.target_system
        eta = min_inc.eta
        assert eta in find_morphisms(S, S_prime), "eta must be a valid morphism in Raw^adm"

        for M in complete_models:
            morphisms_S_to_M = find_morphisms(S, M)
            for f in morphisms_S_to_M:
                morphisms_tested += 1

                morphisms_Sprime_to_M = find_morphisms(S_prime, M)
                factoring_f_bars = [
                    f_bar for f_bar in morphisms_Sprime_to_M
                    if tuple(f_bar[eta[v]] for v in range(n)) == f
                ]

                if len(factoring_f_bars) != 1:
                    reason = (
                        "Non-existence (count=0)" if len(factoring_f_bars) == 0
                        else f"Non-uniqueness (count={len(factoring_f_bars)})"
                    )
                    details = (
                        f"Countermodel found: S={S.profile}, w={w}, "
                        f"M={M.profile}, f={f}, {reason}"
                    )
                    countermodels.append(details)

    if morphisms_tested == 0:
        status = "INCONCLUSIVE (0 licensed increments generated in naive candidate family; 0 morphisms tested; no empirical support claimed)"
    elif countermodels:
        status = f"COUNTERMODELS_FOUND ({len(countermodels)} countermodels)"
    else:
        status = f"NO_COUNTERMODELS_IN_TESTED_RANGE ({morphisms_tested} morphisms tested)"

    return SearchResult(
        num_systems_checked=systems_checked,
        num_witnesses_analyzed=witnesses_analyzed,
        num_valid_increments=valid_increments_count,
        num_morphisms_tested=morphisms_tested,
        countermodels_found=len(countermodels),
        countermodel_details=countermodels[:10],
        status=status,
    )


if __name__ == "__main__":
    print("Running finite countermodel search for S6 initiality...")
    res = search_s6_countermodels(max_vertices=3, contexts=("c_0", "c_1"))
    print(f"Systems checked: {res.num_systems_checked}")
    print(f"Witnesses analyzed: {res.num_witnesses_analyzed}")
    print(f"Valid increments generated: {res.num_valid_increments}")
    print(f"Morphisms tested: {res.num_morphisms_tested}")
    print(f"Countermodels found: {res.countermodels_found}")
    print(f"Status: {res.status}")
    if res.countermodels_found > 0:
        for detail in res.countermodel_details:
            print("  *", detail)
    elif res.num_morphisms_tested == 0:
        print("Search inconclusive: 0 licensed increments generated in naive candidate family; 0 morphisms tested; no empirical support claimed.")
        print("Lemma S6 remains an open conjecture (PL-000-1).")
    else:
        print(f"Zero countermodels found across {res.num_morphisms_tested} tested morphisms.")
        print("General initiality remains open as Lemma S6 (PL-000-1).")
