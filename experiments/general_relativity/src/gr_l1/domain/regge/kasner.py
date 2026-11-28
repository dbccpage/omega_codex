"""Exact rational Kasner curved vacuum metric jet benchmark (Ricci = 0, Riemann != 0).

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

from gr_l1.domain.regge.conformal_descent import (
    ConformalEdgeTable,
    Terms,
    kasner_pinch_continuation,
)
from gr_l1.domain.result import DomainError, Err, Ok, Result


def _parse_rational(value: object, label: str) -> Result[Fraction, DomainError]:
    if isinstance(value, bool):
        return Err(
            DomainError("BOOL_NOT_ALLOWED", f"{label} cannot be bool"),
            refusal=True,
        )
    if isinstance(value, float):
        return Err(
            DomainError("FLOAT_NOT_ALLOWED", f"{label} must be exact rational, not float"),
            refusal=True,
        )
    if isinstance(value, (int, Fraction)):
        return Ok(Fraction(value))
    if isinstance(value, str):
        try:
            return Ok(Fraction(value))
        except ValueError:
            return Err(
                DomainError("INVALID_RATIONAL", f"Invalid rational {label}: {value!r}"),
                refusal=True,
            )
    return Err(
        DomainError("INVALID_RATIONAL", f"Unsupported type for {label}: {type(value).__name__}"),
        refusal=True,
    )


def _kasner_riemann_at_unit_time(
    exponents: Sequence[Fraction],
) -> tuple[list[Fraction], dict[tuple[int, int, int, int], Fraction]]:
    metric = [Fraction(-1), Fraction(1), Fraction(1), Fraction(1)]
    inverse = metric[:]
    first = [Fraction(0)] + [2 * x for x in exponents]
    second = [Fraction(0)] + [2 * x * (2 * x - 1) for x in exponents]
    inv_first = [-inverse[i] ** 2 * first[i] for i in range(4)]

    def dg(i: int, j: int, d: int) -> Fraction:
        return first[i] if i == j and d == 0 else Fraction(0)

    def ddg(i: int, j: int, d: int, e: int) -> Fraction:
        return second[i] if i == j and d == 0 and e == 0 else Fraction(0)

    def gamma(a: int, b: int, c: int) -> Fraction:
        return inverse[a] * (dg(a, c, b) + dg(a, b, c) - dg(b, c, a)) / 2

    def dgamma(a: int, b: int, c: int, d: int) -> Fraction:
        invpart = inv_first[a] if d == 0 else Fraction(0)
        return (
            invpart * (dg(a, c, b) + dg(a, b, c) - dg(b, c, a))
            + inverse[a] * (ddg(a, c, b, d) + ddg(a, b, c, d) - ddg(b, c, a, d))
        ) / 2

    riemann_map: dict[tuple[int, int, int, int], Fraction] = {}
    for a in range(4):
        for b in range(4):
            for c in range(4):
                for d in range(4):
                    contr = sum(
                        (
                            gamma(a, c, e) * gamma(e, d, b) - gamma(a, d, e) * gamma(e, c, b)
                            for e in range(4)
                        ),
                        Fraction(0),
                    )
                    riemann_map[(a, b, c, d)] = dgamma(a, d, b, c) - dgamma(a, c, b, d) + contr
    return metric, riemann_map


def _kasner_tensors_at_unit_time(
    exponents: Sequence[Fraction],
) -> tuple[list[list[Fraction]], int, Fraction]:
    metric, riemann_map = _kasner_riemann_at_unit_time(exponents)
    ricci = [
        [sum((riemann_map[(a, b, a, d)] for a in range(4)), Fraction(0)) for d in range(4)]
        for b in range(4)
    ]
    terms = [
        (a, b, c, d, metric[a] * val)
        for (a, b, c, d), val in riemann_map.items()
        if metric[a] * val != 0
    ]
    kretschmann = sum(
        (metric[a] * metric[b] * metric[c] * metric[d] * val**2 for a, b, c, d, val in terms),
        Fraction(0),
    )
    return ricci, len(terms), kretschmann


def evaluate_kasner_vacuum_jet(
    exponents: Sequence[object] = (Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)),
    t: object = Fraction(1),
) -> Result[dict[str, object], DomainError]:
    """Evaluate exact rational Kasner vacuum jet (Ricci=0, Kretschmann>0) at t>0."""
    t_res = _parse_rational(t, "t")
    if isinstance(t_res, Err):
        return t_res
    t_val = t_res.value
    if t_val <= 0:
        return Err(
            DomainError("NONPOSITIVE_TIME", f"Kasner time t must be > 0, got {t_val}"),
            refusal=True,
        )
    if len(exponents) != 3:
        return Err(
            DomainError("INVALID_EXPONENTS", "Expected exactly 3 Kasner exponents"),
            refusal=True,
        )
    p_vals: list[Fraction] = []
    for idx, item in enumerate(exponents):
        p_res = _parse_rational(item, f"exponents[{idx}]")
        if isinstance(p_res, Err):
            return p_res
        p_vals.append(p_res.value)

    if sum(p_vals, Fraction(0)) != 1 or sum((x * x for x in p_vals), Fraction(0)) != 1:
        return Err(
            DomainError(
                "INVALID_KASNER_EXPONENTS",
                f"Exponents {p_vals} violate sum(p)=1 and sum(p^2)=1",
            ),
            refusal=True,
        )
    # By coordinate time-rescaling in the orthonormal coframe, Ricci scales by t^-2 and
    # Kretschmann invariant scales by t^-4 while maintaining exact rational values.
    ricci_unit, nz_count, kretschmann_unit = _kasner_tensors_at_unit_time(p_vals)
    t_sq = t_val * t_val
    ricci_scaled = [[val / t_sq for val in row] for row in ricci_unit]
    kretschmann_scaled = kretschmann_unit / (t_sq * t_sq)
    metric_terms = ",".join(f"t^({2 * p})" for p in p_vals)
    return Ok(
        {
            "metric": f"diag(-1,{metric_terms})",
            "evaluation_point": f"t={t_val}",
            "kasner_exponents": [str(x) for x in p_vals],
            "ricci": [[str(x) for x in row] for row in ricci_scaled],
            "nonzero_lower_riemann_components": nz_count,
            "kretschmann": str(kretschmann_scaled),
            "verdict": "curvature_nonzero_is_not_a_vacuum_equation_failure",
            "authority_effect": "None",
        }
    )


def curved_vacuum_test() -> dict[str, object]:
    """Run canonical (2/3, 2/3, -1/3) Kasner t=1 benchmark (Ricci=0, K=64/27)."""
    res = evaluate_kasner_vacuum_jet()
    if isinstance(res, Err):
        raise RuntimeError(res.error.message)
    out = res.value
    if out["kretschmann"] != "64/27":
        raise RuntimeError(f"Expected Kretschmann 64/27, got {out['kretschmann']}")
    return out


def build_kasner_simplicial_table(
    exponents: Sequence[object] = (Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)),
    u: object = Fraction(1, 2),
) -> Result[ConformalEdgeTable, DomainError]:
    """Construct exact rational orthogonal Kasner 4-simplex table at t = u^D."""
    u_res = _parse_rational(u, "u")
    if isinstance(u_res, Err):
        return u_res
    if u_res.value <= 0:
        return Err(
            DomainError("NONPOSITIVE_TIME", f"Kasner parameter u must be > 0, got {u_res.value}"),
            refusal=True,
        )
    pinch_res = kasner_pinch_continuation(exponents, (u_res.value,))
    if isinstance(pinch_res, Err):
        return pinch_res
    step = pinch_res.value.steps[0]
    jet_res = evaluate_kasner_vacuum_jet(exponents, step.proper_time_t)
    if isinstance(jet_res, Err):
        return jet_res
    terms = Terms(
        node_id="kasner_simplicial_table",
        holds_on=("conformal_ratio_class", "causal_order", "kasner_vacuum_exponents"),
    )
    return Ok(
        ConformalEdgeTable(
            edges=step.table.edges,
            edge_squares=step.table.edge_squares,
            four_simplices=step.table.four_simplices,
            terms=terms,
        )
    )


__all__ = [
    "build_kasner_simplicial_table",
    "curved_vacuum_test",
    "evaluate_kasner_vacuum_jet",
    "kasner_pinch_continuation",
]
