"""Driver A — the Branch Explorer (specs/SPEC_reasoning_upgrade.md §4).

Layer 1 (``evaluate`` + ``attach_branches``) retains every tied class. A
declared ``SearchPolicy`` spends the engine's *existing* authorization license
to select which retained branches to expand: each selection is a ``License``
whose granter is the policy id — a declared choice, never a derivation.
Expansion goes through ``apply_authorized`` (Layer-1 replay-certified).
Pruning is by a declared rule and is recorded, never silent.

This driver explores *responses* to a supplied demand. It does not generate
the demand (AE-NOGEN holds).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Optional, Protocol

from .candidates import Bounds, Measure
from .dcnf import DCNFViolation, census_ok, check_kind_and_grade
from .engine import License, Node, apply_authorized, attach_branches, evaluate
from .grades import Grade
from .iso import class_key
from .kernel import Pair
from .observe import collapsed_pairs, separable

BranchKey = str
Score = tuple[tuple[str, int], ...]
PruneRule = Callable[[BranchKey, Node, Pair], Optional[str]]


class ExploreRefusal(ValueError):
    """There is no retained tie set to branch over at this node."""


@dataclass(frozen=True)
class Authorization:
    """A policy's request to expand one retained class, with its reason."""

    class_index: int
    justification: str


class SearchPolicy(Protocol):
    """A DECLARED authorizer. Its choices are choices, not derivations."""

    @property
    def policy_id(self) -> str: ...

    def select(self, node: Node) -> tuple[Authorization, ...]: ...


@dataclass(frozen=True)
class ExploreAll:
    """Declared policy: authorize every retained branch — branch on the tie."""

    policy_id: str = "explore_all"

    def select(self, node: Node) -> tuple[Authorization, ...]:
        return tuple(
            Authorization(i, "explore every retained class") for i in range(len(node.children))
        )


@dataclass(frozen=True)
class ExploreSubset:
    """Declared policy: authorize a declared subset; the rest stay open."""

    indices: tuple[int, ...]
    policy_id: str = "explore_subset"
    justification: str = "explore the declared subset"

    def select(self, node: Node) -> tuple[Authorization, ...]:
        return tuple(Authorization(i, self.justification) for i in self.indices)


@dataclass(frozen=True)
class BranchRecord:
    """The audit trail of one explore step. Grade is REPRESENTATION by DCNF."""

    node_id: str
    tie_set: tuple[BranchKey, ...]
    selected: tuple[BranchKey, ...]
    policy_id: str
    justification: str
    downstream_score: tuple[tuple[BranchKey, Score], ...]
    kind: str = "chosen"
    grade: Grade = Grade.REPRESENTATION
    scope: str = ""


@dataclass(frozen=True)
class PruneRecord:
    node_id: str
    dropped: BranchKey
    reason: str


@dataclass(frozen=True)
class ExploreResult:
    record: BranchRecord
    prunes: tuple[PruneRecord, ...]
    expanded: tuple[tuple[BranchKey, Node], ...]
    open_: tuple[BranchKey, ...]


def branch_key(parent: Node, index: int) -> BranchKey:
    """Deterministic identity of a retained class: its index and its class key."""
    child = parent.children[index]
    delta = child.proposals[-1].delta
    req = parent.requirement
    assert delta is not None and req is not None
    return f"class_{index}|{class_key(parent.regime, req, delta)}"


def prune_non_separating(key: BranchKey, expanded: Node, req: Pair) -> Optional[str]:
    """Declared prune rule: drop an expansion that does not separate the demand."""
    if not separable(expanded.regime, req[0], req[1]):
        return "does_not_separate_requirement"
    return None


def explore(
    node: Node,
    policy: SearchPolicy,
    measure: Measure,
    bounds: Bounds,
    node_id: str = "root",
    prune_rule: PruneRule = prune_non_separating,
) -> ExploreResult:
    """Evaluate, branch on the retained tie, authorize by policy, expand, score, prune.

    Contracts enforced here: A1 (the tie set is exactly Layer 1's retained
    classes), A2 (selected ⊆ tie set), A3 (record grade/kind/wording), A4
    (every expansion is replay-certified), A5 (census: nothing dropped silently).
    """
    ev = evaluate(node, measure, bounds)
    er = ev.eval_result
    if er is None or er.cost is None or ev.requirement is None:
        raise ExploreRefusal("no retained tie set at this node; nothing to branch over")
    req = ev.requirement
    branched = attach_branches(ev)
    children = branched.children
    n = len(children)
    keys = tuple(branch_key(branched, i) for i in range(n))
    if n != len(er.classes):
        raise DCNFViolation(
            f"A1: attached branches ({n}) differ from Layer 1's retained classes ({len(er.classes)})"
        )
    auths = policy.select(branched)
    for auth in auths:
        if type(auth.class_index) is not int or not 0 <= auth.class_index < n:
            raise DCNFViolation(
                f"A2: policy {policy.policy_id!r} authorized class_index {auth.class_index}, "
                f"which is not in the retained tie set of size {n}"
            )
        # The justification becomes the license scope; a blank one would be denied
        # by apply_authorized and then misread as a Layer-1 refusal.
        if type(auth.justification) is not str or not auth.justification.strip():
            raise DCNFViolation(
                f"A3: policy {policy.policy_id!r} authorized a branch without a justification"
            )
    selected_idx: list[int] = []
    for auth in auths:
        if auth.class_index not in selected_idx:
            selected_idx.append(auth.class_index)
    expanded: list[tuple[BranchKey, Node]] = []
    prunes: list[PruneRecord] = []
    scores: list[tuple[BranchKey, Score]] = []
    for auth in auths:
        i = auth.class_index
        if any(k == keys[i] for k, _ in expanded) or any(p.dropped == keys[i] for p in prunes):
            continue
        lic = License(
            granted=True, granter=policy.policy_id, scope=auth.justification, target_class=i
        )
        out = apply_authorized(children[i], lic)
        if out is None:
            prunes.append(PruneRecord(node_id, keys[i], "layer1_refused_apply"))
            continue
        if not out.certified():
            raise DCNFViolation(f"A4: expansion of {keys[i]} is not replay-certified")
        score: Score = (
            ("separates", int(separable(out.regime, req[0], req[1]))),
            ("leftover_collapsed_pairs", len(collapsed_pairs(out.regime))),
        )
        scores.append((keys[i], score))
        reason = prune_rule(keys[i], out, req)
        if reason is None:
            expanded.append((keys[i], out))
        else:
            prunes.append(PruneRecord(node_id, keys[i], reason))
    open_ = tuple(keys[i] for i in range(n) if i not in selected_idx)
    census_ok(len(expanded), len(prunes), len(open_), n)
    justification = "; ".join(sorted({a.justification for a in auths})) or "no branch authorized"
    record = BranchRecord(
        node_id=node_id,
        tie_set=keys,
        selected=tuple(keys[i] for i in selected_idx),
        policy_id=policy.policy_id,
        justification=justification,
        downstream_score=tuple(scores),
    )
    check_kind_and_grade(record.kind, record.grade, record.justification, record.scope)
    return ExploreResult(record, tuple(prunes), tuple(expanded), open_)
