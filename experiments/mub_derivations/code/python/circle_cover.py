# SPDX-License-Identifier: Apache-2.0
"""Exact scalar and chart checks for the deposited equal-sign quaternionic S¹ cover."""
import hashlib
import json
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

CERT = Path(__file__).resolve().parents[2] / "lean4/MUB/v_eq_iu_compact_cover.json"
FILE_HASH = "db548f56be67ffd6f3a056a890d1b49293d6d1cb3cd10ac53b8420cdde716ca7"
SCALE = 10**14
EIGHTH = Q(1, 8)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def ceil_root(n):
    return 1 + isqrt(n-1)


def interval_point(row, key):
    den = int(row[key+"_den"])
    require(den > 0, "invalid interval denominator")
    return Q(int(row[key+"_num"]), den)


def cubic_bound(row):
    rank, k = row["rank"], row["k_dim"]
    require(0 < rank <= 20 and k == 28-rank, "invalid Pluecker dimensions")
    require(row["kind"] == "cubic" and row["quad_lhs"] is None, "unexpected obstruction kind")
    gw, ew, sw, gv, ev, sv = (Q(row[key]) for key in
                              ("g_w", "e_w", "s_w_lo", "g_v", "e_v", "s_v_lo"))
    for g, e, s in ((gw, ew, sw), (gv, ev, sv)):
        require(0 <= g < Q(1,100) and 0 <= e < Q(1,10) and
                s > 0 and (s+e)**2 <= 1-g, "invalid lower singular-value bound")
    dh, dt, dq, z, left, rem = (Q(row[key]) for key in
                                ("d_h", "d_t", "d_q", "z_max", "norm_l", "rem_e"))
    require(min(dh, dt, dq, left, rem) >= 0 and sw**2*sv*z >= 1, "invalid perturbation data")
    trace_round = Q(ceil_root(2*k), 2*SCALE)
    require(dt >= 3*(ew*(2*(1+gw)+ew)*(1+gv+ev) + (1+gw)**2*ev)+trace_round,
            "understated trace perturbation")
    monomials = k*(k+1)//2
    require(dq >= Q(7,2)*ev*(2*(1+gv)+ev)+Q(ceil_root(35*monomials), SCALE),
            "understated quadratic perturbation")
    require(dt*z < 1, "nonpositive normalization denominator")
    upper = Q(row["cube_upper_norm"])
    require((rem+left*dq)*(z/(1-dt*z))**3/8 <= upper < EIGHTH,
            "failed normalized cubic obstruction")
    if row["cube_upper_z2"] is not None:
        require(2*dt < Q(1,2) and Q(row["cube_upper_z2"]) >= 8*(rem+left*dq),
                "invalid alternative cubic bound")
    require(Q(row["strict_margin"]) == EIGHTH-upper, "incorrect strict margin")
    return upper


def replay(path):
    raw = Path(path).read_bytes()
    data = json.loads(raw)
    expected = [(l, sign, chart) for l in (0, 1) for sign in (1, -1) for chart in ("East", "West")]
    require([(a["l"], a["sign"], a["chart"]) for a in data["arcs"]] == expected,
            "invalid component/chart partition")
    # East(t) = (1-t²,2t)/(1+t²); West(t) is its negative.
    def chart_endpoint(sign, t):
        return (Q(sign*(1-t*t),1+t*t), Q(sign*2*t,1+t*t))
    require(all(chart_endpoint(1, t) == chart_endpoint(-1, -t) for t in (-1, 1)),
            "chart endpoints do not glue")
    global_worst = Q(0)
    deepest = count = 0
    for arc in data["arcs"]:
        require(Q(arc["t_min"]) == -1 and Q(arc["t_max"]) == 1 and
                arc["exceptional_count"] == 0 and arc["exceptional_brackets"] == [] and
                arc["fully_certified"] and arc["endpoints_glued_contiguously"], "incomplete arc")
        rows = arc["subintervals"]
        require(rows and len(rows) == arc["subinterval_count"], "incorrect interval count")
        previous = Q(-1)
        worst = Q(0)
        for row in rows:
            lo, hi, mid = (interval_point(row, key) for key in ("t_lo", "t_hi", "t_mid"))
            depth = row["depth"]
            require(0 <= depth <= 32 and lo == previous and hi-lo == Q(1,2048*2**depth)
                    and 2*mid == lo+hi, "incorrect interval endpoints or midpoint")
            previous = hi
            worst = max(worst, cubic_bound(row))
        depth = max(row["depth"] for row in rows)
        require(previous == 1 and arc["max_depth_reached"] == depth and
                Q(arc["worst_cube_upper_norm"]) == worst and
                Q(arc["min_strict_margin"]) == EIGHTH-worst, "incorrect arc summary")
        global_worst = max(global_worst, worst)
        deepest = max(deepest, depth)
        count += len(rows)
    require(data["max_depth_reached"] == deepest and data["total_subintervals"] == count and
            data["total_exceptional_brackets"] == 0 and data["full_s1_gluing_verified"] and
            data["accepted"] and Q(data["worst_cube_upper_norm"]) == global_worst and
            Q(data["min_strict_margin"]) == EIGHTH-global_worst, "incorrect cover summary")
    # The deposited Rust format hashes the literal arcs array including its whitespace.
    _, sep, arcs = raw.partition(b'  "arcs": ')
    require(sep and arcs.endswith(b'\n}\n'), "missing canonical arcs array")
    digest = hashlib.sha256(arcs[:-3]).hexdigest()
    file_digest = hashlib.sha256(raw).hexdigest()
    require(data["payload_sha256"] == digest and file_digest == FILE_HASH, "incorrect edition digest")
    return dict(total_subintervals=count, total_exceptional_brackets=0, payload_sha256=digest,
                file_sha256=file_digest, full_s1_gluing_verified=True, accepted=True,
                worst_cube_upper_norm=str(global_worst), min_strict_margin=str(EIGHTH-global_worst))
