"""Checked finite panel scheduling under a monotone feasibility predicate.

AuthorityEffect: None. Scheduling a budget does not validate that budget or
certify its mathematical inputs. Predicates must be deterministic and monotone
from false to true on the declared integer grid.
"""

from __future__ import annotations

from collections.abc import Callable


class PanelSearchExhausted(RuntimeError):
    """The declared finite search has no feasible upper bracket."""

    terminal = "EXHAUSTED"

    def __init__(self, label: str, lower: int, upper: int, step: int, last_checked: int) -> None:
        self.label = label
        self.lower = lower
        self.upper = upper
        self.step = step
        self.last_checked = last_checked
        super().__init__(
            f"{label}: EXHAUSTED within [{lower}, {upper}] step={step}; "
            f"no feasible upper bracket at last_checked={last_checked}"
        )


class PanelSearchInfeasible(ValueError):
    """A fixed error floor already prevents the requested finite schedule."""

    terminal = "INFEASIBLE"


def first_feasible_panel(
    feasible: Callable[[int], bool],
    lower: int,
    upper: int,
    *,
    step: int = 1,
    label: str = "panel search",
) -> int:
    """Least feasible multiple of step in [lower, upper], conditionally.

    Completeness/minimality require the declared monotone deterministic
    predicate. The finite upper bracket is checked before binary search.
    Searching grid indices (not rounded panel midpoints) ensures strict
    interval reduction even for a two-point Simpson bracket.
    """
    if any(type(value) is not int for value in (lower, upper, step)):
        raise ValueError("integer lower, upper, and step required")
    if lower < 1 or upper < lower or step < 1:
        raise ValueError("positive nonempty panel interval and positive step required")
    first = (lower + step - 1) // step
    last = upper // step
    if first > last:
        raise ValueError("declared interval contains no admissible panel count")
    last_panel = last * step
    if not feasible(last_panel):
        raise PanelSearchExhausted(label, lower, upper, step, last_panel)
    lo, hi = first, last
    while lo < hi:
        mid = (lo + hi) // 2
        if feasible(mid * step):
            hi = mid
        else:
            lo = mid + 1
    result = lo * step
    if not feasible(result):
        raise PanelSearchExhausted(label, lower, upper, step, result)
    return result
