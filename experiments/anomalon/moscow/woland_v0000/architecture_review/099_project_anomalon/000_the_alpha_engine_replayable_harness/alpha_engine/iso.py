"""Small-regime isomorphism: datum and form bijections.

Presentation tokens are forgotten. Not proved equivalent to the sealed
iso module. Completeness of the key is claimed only for the local
form+instance grammar on Challenge-3 L/F bases.
"""

from __future__ import annotations

from itertools import permutations

from .candidates import Delta, NewForm, NewInst, apply_delta
from .kernel import Pair, Regime


def _insts_relabel(
    insts: frozenset[tuple[int, tuple[int, ...]]],
    form_map: tuple[int, ...],
    data_map: tuple[int, ...],
) -> frozenset[tuple[int, tuple[int, ...]]]:
    out: set[tuple[int, tuple[int, ...]]] = set()
    for f, args in insts:
        out.add((form_map[f], tuple(data_map[a] for a in args)))
    return frozenset(out)


def isomorphic(a: Regime, b: Regime) -> bool:
    if len(a.data) != len(b.data) or len(a.forms) != len(b.forms):
        return False
    if sorted(a.forms) != sorted(b.forms):
        return False
    n, m = len(a.data), len(a.forms)
    if n > 6 or m > 4:
        raise ValueError("iso search bound exceeded; refuse rather than guess")
    for dp in permutations(range(n)):
        data_map = tuple(dp)
        reqs_a = frozenset(
            (min(data_map[i], data_map[j]), max(data_map[i], data_map[j])) for i, j in a.reqs
        )
        if reqs_a != b.reqs:
            continue
        for fp in permutations(range(m)):
            form_map = tuple(fp)
            if any(a.forms[i] != b.forms[form_map[i]] for i in range(m)):
                continue
            if _insts_relabel(a.insts, form_map, data_map) != b.insts:
                continue
            rules_a = frozenset(form_map[f] for f in a.rules)
            if rules_a != b.rules:
                continue
            return True
    return False


# A form's occupancy: its arity paired with the sorted distinct argument tuples
# stored for it. A class key is the datum count with the sorted occupancy list.
Occ = tuple[int, tuple[tuple[int, ...], ...]]
ClassKey = tuple[int, tuple[Occ, ...]]


def class_key(base: Regime, req: Pair, delta: Delta) -> ClassKey:
    """Cheap key: arity of the new form and which required endpoint is marked.

    Distinct arities are never isomorphic. Marks on the two required
    endpoints of a two-datum Challenge-3 L base are isomorphic; the key
    therefore forgets the endpoint for arity comparison by using a
    sorted occupancy pattern after applying the delta.
    """
    r = apply_delta(base, delta, req)
    arities = r.forms
    # occupancy: for each form, the sorted tuple of distinct args used
    occ: list[Occ] = []
    for f, arity in enumerate(arities):
        used: set[tuple[int, ...]] = set()
        for ff, args in r.insts:
            if ff == f:
                used.add(args)
        occ.append((arity, tuple(sorted(used))))
    occ_sorted: tuple[Occ, ...] = tuple(sorted(occ))
    return (len(r.data), occ_sorted)


def quotient_classes(
    base: Regime, req: Pair, deltas: tuple[Delta, ...]
) -> tuple[tuple[Delta, ...], ...]:
    """Partition by pairwise isomorphism of the applied regimes.

    Does not consult ``class_key``. Presentation tokens are forgotten
    by ``isomorphic``.
    """
    remaining = list(deltas)
    classes: list[tuple[Delta, ...]] = []
    while remaining:
        seed = remaining.pop(0)
        seed_r = apply_delta(base, seed, req)
        group: list[Delta] = [seed]
        kept: list[Delta] = []
        for d in remaining:
            if isomorphic(seed_r, apply_delta(base, d, req)):
                group.append(d)
            else:
                kept.append(d)
        remaining = kept
        classes.append(tuple(group))
    return tuple(classes)


def arity_of(delta: Delta) -> int:
    for it in delta:
        if isinstance(it, NewForm):
            return it.arity
    raise ValueError("delta has no form")


def endpoint_of(delta: Delta) -> int:
    for it in delta:
        if isinstance(it, NewInst) and it.args:
            return it.args[0]
    raise ValueError("delta has no instance")
