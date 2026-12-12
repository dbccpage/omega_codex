"""Three-phase engine: proposal, evaluation, authorization.

Evaluation never mutates the declared base and returns EvalResult; it
does not emit Tie/UniqueClass/UniqueDelta/None, does not run ledger,
gates, custody, or claim schemas, and does not record a license as an
Event. Validity and quotient replay live in apply_delta. Authorization
is a recorded License on a successful apply, not an object-language
event. A denied license returns None and does not write node.license.
This package has no revoke API. Tied classes are retained. No UCB, no
auto-apply, no endogenous demand generator.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Literal, Optional

from .candidates import Bounds, Delta, Measure, min_responses, mu1, mu2
from .iso import quotient_classes
from .kernel import (
    GENESIS_F,
    GENESIS_L,
    AdmissionError,
    Event,
    Impose,
    Pair,
    Regime,
    Supply,
    certify,
    replay,
    step,
)
from .observe import collapsed_pairs, separable

Phase = Literal["proposal", "evaluation", "authorization"]
NodeStatus = Literal["open", "separated", "refused", "bound"]


@dataclass(frozen=True)
class License:
    """Metatheoretic authorization record. Not an object-language event.

    ``target_class < 0`` is a refusal. A non-negative index is not a
    selector among tied classes; the child's proposed delta is applied.
    """

    granted: bool
    granter: str
    scope: str
    target_class: int


@dataclass(frozen=True)
class Proposal:
    """Untrusted offering. Recording it does not change the regime."""

    kind: str
    payload: str
    delta: Optional[Delta] = None


@dataclass(frozen=True)
class EvalResult:
    measure: Measure
    cost: Optional[tuple[int, int]]
    classes: tuple[tuple[Delta, ...], ...]
    unsatisfied: tuple[Pair, ...]
    note: str
    # The bounds ``evaluate`` ran under, so ``apply_authorized`` can re-run it.
    bounds: Optional[Bounds] = None


@dataclass(frozen=True)
class Node:
    history: tuple[Event, ...]
    regime: Regime
    requirement: Optional[Pair]
    proposals: tuple[Proposal, ...]
    eval_result: Optional[EvalResult]
    license: Optional[License]
    status: NodeStatus
    children: tuple["Node", ...] = ()

    def certified(self) -> bool:
        return certify(self.history, self.regime)


def genesis_l_node() -> Node:
    r = replay(GENESIS_L)
    return Node(
        history=GENESIS_L,
        regime=r,
        requirement=(0, 1),
        proposals=(),
        eval_result=None,
        license=None,
        status="open",
    )


def genesis_f_node() -> Node:
    """Reading F: three admitted tokens; requirement is the (1, 2) pair."""
    r = replay(GENESIS_F)
    return Node(
        history=GENESIS_F,
        regime=r,
        requirement=(1, 2),
        proposals=(),
        eval_result=None,
        license=None,
        status="open",
    )


def evaluate(node: Node, measure: Measure, bounds: Bounds) -> Node:
    """Pure evaluation. Returns a copy with EvalResult; regime unchanged.

    Does not emit Tie, UniqueClass, UniqueDelta, or None. Does not run
    ledger, gates, custody, or claim schemas. Does not record License
    as an Event. ``apply_delta`` (not this function) replays Impose plus
    a delta into a computed child used for validity and the quotient;
    those children are discarded.
    """
    req = node.requirement
    if req is None:
        er = EvalResult(measure, None, (), (), "no requirement", bounds)
        return Node(
            node.history,
            node.regime,
            node.requirement,
            node.proposals,
            er,
            node.license,
            node.status,
            node.children,
        )
    base = node.regime
    minima = min_responses(base, req, measure, bounds)
    if minima is None:
        er = EvalResult(
            measure, None, (), collapsed_pairs(base), "no valid response in grammar", bounds
        )
        return Node(
            node.history,
            base,
            req,
            node.proposals,
            er,
            node.license,
            "refused",
            node.children,
        )
    classes = quotient_classes(base, req, minima)
    first = minima[0]
    cost = (mu1(first), mu2(first)[1])
    er = EvalResult(measure, cost, classes, collapsed_pairs(base), "minima retained", bounds)
    return Node(
        node.history,
        base,
        req,
        node.proposals,
        er,
        node.license,
        node.status,
        node.children,
    )


def attach_branches(node: Node) -> Node:
    """One child per eval class. Children remain at the parent regime."""
    if node.eval_result is None:
        raise ValueError("evaluation required before branching")
    children: list[Node] = []
    for idx, cls in enumerate(node.eval_result.classes):
        prop = Proposal("enumerated_delta", f"class_{idx}", cls[0])
        child = Node(
            history=node.history,
            regime=node.regime,
            requirement=node.requirement,
            proposals=node.proposals + (prop,),
            eval_result=node.eval_result,
            license=None,
            status="open",
            children=(),
        )
        children.append(child)
    return Node(
        node.history,
        node.regime,
        node.requirement,
        node.proposals,
        node.eval_result,
        node.license,
        node.status,
        tuple(children),
    )


def apply_authorized(node: Node, license: License) -> Optional[Node]:
    """Apply the child's proposed delta only if the license grants it.

    Returns None when unauthorized, when the granter or scope is not a
    non-blank string, when ``target_class`` is not an index into the
    evaluated classes, when no delta is proposed or the delta is in no
    evaluated class, when the node's regime is not the replay of its
    history, when ``node.eval_result`` is not what ``evaluate`` returns for
    this node under its recorded measure and bounds (a hand-built or edited
    evaluation), or when the delta is not admissible (``AdmissionError``).
    A unique mu2 class is still a proposal: it is
    not auto-applied. ``target_class`` is not a tie selector. Leftover
    collapsed pairs after a licensed apply are observations, not a next
    demand. Lean ``applyAuthorized`` licenses one Event; this function
    applies a Python delta. A denied call does not write ``node.license``
    and does not record a revocation; this package has no revoke API.
    """
    if license.granted is not True:
        return None
    if type(license.granter) is not str or type(license.scope) is not str:
        return None
    if not license.granter.strip() or not license.scope.strip():
        return None
    if not node.proposals:
        return None
    prop = node.proposals[-1]
    if prop.delta is None or node.requirement is None:
        return None
    er = node.eval_result
    if er is None or er.bounds is None:
        return None
    classes = er.classes
    if type(license.target_class) is not int or not 0 <= license.target_class < len(classes):
        return None
    if not any(prop.delta in cls for cls in classes):
        return None
    events: list[Event] = list(node.history)
    req = node.requirement
    from .candidates import delta_events

    try:
        if not certify(node.history, node.regime):
            return None
        bare = Node(node.history, node.regime, req, (), None, None, "open")
        if evaluate(bare, er.measure, er.bounds).eval_result != er:
            return None
        if req not in node.regime.reqs:
            events.append(Impose(req[0], req[1]))
        events.extend(delta_events(prop.delta, len(node.regime.forms)))
        new_hist = tuple(events)
        new_reg = replay(new_hist)
    except AdmissionError:
        return None
    sep = separable(new_reg, req[0], req[1])
    leftover = collapsed_pairs(new_reg)
    status: NodeStatus = "separated" if sep and not leftover else "open"
    return Node(
        history=new_hist,
        regime=new_reg,
        requirement=req,
        proposals=node.proposals,
        eval_result=node.eval_result,
        license=license,
        status=status,
        children=(),
    )


def propose_untrusted(node: Node, text: str) -> Node:
    """LLM-or-human text occupies the proposal slot only."""
    prop = Proposal("untrusted_text", text, None)
    return Node(
        node.history,
        node.regime,
        node.requirement,
        node.proposals + (prop,),
        node.eval_result,
        node.license,
        node.status,
        node.children,
    )


def closure_pairs(regime: Regime, supply_enabled: bool) -> tuple[Pair, ...]:
    """Declared pair-separation closure. Not an endogenous generator.

    supply_enabled is recorded so callers cannot pretend a Supply happened.
    This function never supplies a token.
    """
    if supply_enabled:
        raise ValueError("external supply is a separate policy; this function does not supply")
    return collapsed_pairs(regime)


def record_supply(node: Node, token: str) -> Node:
    """Presentation: append Supply; regime unchanged."""
    hist = node.history + (Supply(token),)
    r = step(node.regime, Supply(token))
    return Node(
        hist,
        r,
        node.requirement,
        node.proposals,
        node.eval_result,
        node.license,
        node.status,
        node.children,
    )
