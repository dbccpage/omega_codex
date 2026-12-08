"""Declared local candidate grammar: two-item form + instance.

This is narrower than the sealed enumerator (AE-GRAMMAR-BOUND). It is
enough to exhibit the unary mark and the mu1 arity tie inside max_arity.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Literal, Optional, Union

from .kernel import (
    AdmitForm,
    AdmitInst,
    Event,
    Impose,
    Pair,
    Regime,
    replay,
)
from .observe import separable

Measure = Literal["mu1", "mu2"]


@dataclass(frozen=True)
class NewForm:
    arity: int


@dataclass(frozen=True)
class NewInst:
    """Instance of the form added by the same delta (form index = n_forms)."""

    args: tuple[int, ...]


Item = Union[NewForm, NewInst]
Delta = tuple[Item, ...]


@dataclass(frozen=True)
class Bounds:
    """Local enumerator bound. No ``max_items`` field: the grammar is two-item."""

    max_arity: int = 2


def mu1(delta: Delta) -> int:
    return len(delta)


def mu2(delta: Delta) -> tuple[int, int]:
    arity_sum = sum(it.arity for it in delta if isinstance(it, NewForm))
    return (len(delta), arity_sum)


def delta_events(delta: Delta, n_forms: int) -> tuple[Event, ...]:
    """Admit the new form, then instantiate that newly added form index."""
    events: list[Event] = []
    form_index = n_forms
    for it in delta:
        if isinstance(it, NewForm):
            events.append(AdmitForm(it.arity))
            form_index = n_forms  # the newly appended form
        else:
            events.append(AdmitInst(form_index, it.args))
    return tuple(events)


def apply_delta(base: Regime, delta: Delta, req: Optional[Pair] = None) -> Regime:
    """Replay Impose (if required) plus the delta into a computed child.

    Used for validity and the isomorphism quotient. The declared base is
    not mutated. This is not evaluation and not authorization.
    """
    history: list[Event] = []
    if req is not None:
        history.append(Impose(req[0], req[1]))
    history.extend(delta_events(delta, len(base.forms)))
    return replay(history, base)


def response_valid(base: Regime, delta: Delta, req: Pair) -> bool:
    try:
        r = apply_delta(base, delta, req)
    except ValueError:
        return False
    i, j = req
    if not separable(r, i, j):
        return False
    for a, b in r.reqs:
        if not separable(r, a, b):
            return False
    return True


def enumerate_form_inst(base: Regime, req: Pair, bounds: Bounds) -> tuple[Delta, ...]:
    """All two-item (NewForm, NewInst) deltas on one required endpoint.

    Arity is in ``1..max_arity``. Instance args are a constant tuple of
    that arity on ``req[0]`` or ``req[1]``. No NewDatum, no NewRuleAll,
    no mixed or fresh args.
    """
    i, j = req
    out: list[Delta] = []
    for arity in range(1, bounds.max_arity + 1):
        for d in (i, j):
            args = tuple(d for _ in range(arity))
            delta: Delta = (NewForm(arity), NewInst(args))
            out.append(delta)
    return tuple(out)


def min_responses(
    base: Regime,
    req: Pair,
    measure: Measure,
    bounds: Bounds,
) -> Optional[tuple[Delta, ...]]:
    candidates = [d for d in enumerate_form_inst(base, req, bounds) if response_valid(base, d, req)]
    if not candidates:
        return None
    if measure == "mu1":
        best = min(mu1(d) for d in candidates)
        return tuple(d for d in candidates if mu1(d) == best)
    best2 = min(mu2(d) for d in candidates)
    return tuple(d for d in candidates if mu2(d) == best2)
