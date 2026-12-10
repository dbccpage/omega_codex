"""Closed-box localization and the moving-space contraction for seed 2312."""

from collections import Counter

from flint import arb, arb_mat


GRID = 1 << 40


def ceiling(value, scale):
    if not value.is_finite():
        raise ArithmeticError("nonfinite enclosure")
    return int((value.upper().fmpq() * scale).ceil())


def localize(witness, shared, columns, radius, plan):
    """Cover both residual norms by integer-addressed closed rectangles."""
    witness.validate_plan(plan)
    if plan["mode"] != "direct":
        raise ValueError("seed 2312 requires a direct tube proposal")
    target = arb(plan["t"])
    ex = shared["centre"]
    R, wcap, scap, _ = witness.colour_product(
        shared["y"], shared["Ti"], columns, radius, shared["T"], w0_prop=plan["w0"],
    )
    wmax = min(ceiling(R, GRID), ceiling(wcap, GRID))
    w = arb(wmax) / GRID
    shift = ex["lam_a"][0] * ex["r"]
    smax = ceiling(scap + shift + ex["kap_q"] * w**2 + ex["kap_q3"] * w**3, GRID)
    stack = [(0, smax, 0, wmax)]
    terminals = Counter()
    while stack:
        a, b, c, d = stack.pop()
        sl, su, wl, wu = (arb(j) / GRID for j in (a, b, c, d))
        bend = ex["kap_q"] * wu**2 + ex["kap_q3"] * wu**3
        strong_min = max(arb(0), (sl - shift - bend).lower())
        if wl > wcap or strong_min > scap or strong_min**2 + wl**2 > R**2:
            terminals["outside"] += 1
        elif ex["nTs_c"] * (su + bend) + ex["nTw_c"] * wu < target:
            terminals["tube"] += 1
        else:
            cap = min(scap.upper(), max(arb(0), (R**2 - wl**2).upper()).sqrt().upper())
            qs, qw = witness.curved_slack(ex, su, wu, s_cap=cap, R=R)
            if sl > ex["g0"][0] + qs or wl > ex["g0"][1] + qw:
                terminals["residual"] += 1
            elif max(b - a, d - c) <= 1:
                raise ArithmeticError("unresolved closed localization box")
            elif b - a >= d - c:
                mid = (a + b) // 2
                stack.extend([(a, mid, c, d), (mid, b, c, d)])
            else:
                mid = (c + d) // 2
                stack.extend([(a, b, c, mid), (a, b, mid, d)])
    return dict(terminals)


def contraction(witness, shared, target, proposal):
    """Bound the moving derivative with the source jets and a strict scalar comparison."""
    ex = shared["centre"]
    model = shared["model"]
    carrier = ex["ET_Lam"]
    prepared = {
        c: dict(v0=arb_mat([[shared["y"][6*r + c, 0]] for r in range(6)]),
                T=arb_mat([[carrier[6*r + c, j] for j in range(4)] for r in range(6)]),
                model=model)
        for c in range(6)
    }
    bounds = {c: {"epsilon": arb(target)} for c in range(6)}
    terms = witness.MV.parts(model, prepared, bounds, list(range(6)),
                             proposal["action"], stored=proposal)
    tail = terms["hessian_error"] + terms["remainder_norm"]
    native = terms["defect"] + terms["linear_norm"] + tail
    millionths = ceiling(native, 10**6)
    if millionths < 10**6:
        return millionths

    # A first-order inverse correction leaves the product of two linear terms.
    V = [arb_mat([[terms["flat"][i, 72*k + j] for j in range(72)] for i in range(72)])
         for k in range(4)]
    products = [a * b for a in V for b in V]
    block = arb_mat([[m[i, j] for m in products for j in range(72)] for i in range(72)])
    norm = witness.C.Z.spectral
    rest = terms["defect"] + norm(terms["constant"]) + tail
    corrected = terms["r"]**2 * norm(block) + (1 + terms["r"] * norm(terms["flat"])) * rest
    millionths = ceiling(corrected, 10**6)
    if millionths >= 10**6:
        raise ArithmeticError("moving-space contraction does not clear one")
    return millionths
