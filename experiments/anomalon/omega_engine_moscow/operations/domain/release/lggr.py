"""Exact LGGR I gluing classification for release-gate comparisons.

The native ``lggr_classify`` action is the witness. This function is the
same arithmetic, so a host receipt can be checked instead of trusted.

AuthorityEffect: None.
"""

from __future__ import annotations

_DEFECT_CLASS = {
    -1: "NegativeGluingDefect",
    0: "ZeroDefect",
    1: "PositiveGluingDefect",
}


def classify_gluing(e1: bool, e2: bool, eg: bool) -> dict[str, object]:
    """Return ΔE = eg − (e1 ∧ e2) and the native defect class.

    ``e1`` and ``e2`` are local gate verdicts. ``eg`` is the end-to-end
    fixture verdict. Local-green global-red is ``NegativeGluingDefect``.
    """
    if type(e1) is not bool or type(e2) is not bool or type(eg) is not bool:
        raise TypeError("lggr comparisons require bool, not int")
    local_product = e1 and e2
    delta_eval = int(eg) - int(local_product)
    return {
        "e1": e1,
        "e2": e2,
        "eg": eg,
        "local_product": local_product,
        "delta_eval": delta_eval,
        "defect_class": _DEFECT_CLASS[delta_eval],
        "has_local_green_global_red": delta_eval == -1,
    }
