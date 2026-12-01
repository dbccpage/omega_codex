#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""F4-formulation solve stages for the global-wall exact certificate.

The certificate coefficients y live in F4 = Q(sqrt2,sqrt3), NOT Q: the
constraint system has F4 coefficients and its solution manifold is an
F4-vector space; rational y admit NO solutions (measured: the rational
component-split system is inconsistent, residual 2.5e-2; the pinning
component rank 328 = 4 x 82 pins the F4-rank at exactly the predicted 82).

Pipeline: value-level float probe (joint rank 135 expected) -> interior AP
-> F4-row selection (value-level greedy; pinning rows split into the two
sqrt5-components) -> exact Bareiss over Z[sqrt2,sqrt3] -> free vars set to
rounded floats (rational part only) -> exact F4 back-substitution."""
from __future__ import annotations

import time
from fractions import Fraction

import numpy as np

import mub6_gw_exact_core as core
import mub6_gw_solve as Sol


def value_float_views(id_rows, id_scale, pin_rows, pin_scale, cr) -> dict:
    """VALUE-level float constraint rows (real geometry, not components)."""
    n = id_rows.shape[0]
    id4 = id_rows.reshape(n, 15876, 2, 4).astype(np.float64)
    id_val = (id4 @ core.F4_FLOAT).reshape(n, -1) / id_scale     # (n, 31752)
    pin8 = pin_rows.reshape(n, 441, 8).astype(np.float64)
    pin_val = (pin8 @ core.E8_FLOAT) / pin_scale                 # (n, 441)
    crf = cr["num"].reshape(15876, 2, 4).astype(np.float64)
    cr_val = (crf @ core.F4_FLOAT).reshape(-1) / cr["den"]       # (31752,)
    return {"id_val": id_val, "pin_val": pin_val, "cr_val": cr_val}


def assemble_f4_system(id_rows, id_scale, cr, pin_rows, sel_id, sel_pin,
                       n_unknowns: int) -> np.ndarray:
    """Object array (n_sel_rows, n_unknowns+1, 4): identity rows (RHS
    cross-multiplied to integers) then pinning rows (two F4 rows per
    selected value coordinate: plain and sqrt5 components; RHS 0)."""
    rows = []
    id4 = id_rows.reshape(id_rows.shape[0], 31752, 4)
    cr4 = cr["num"].reshape(31752, 4)
    cr_den = int(cr["den"])
    for idx in sel_id:
        r = np.zeros((n_unknowns + 1, 4), dtype=object)
        r[:n_unknowns] = id4[:, idx, :].astype(object) * cr_den
        r[n_unknowns] = cr4[idx].astype(object) * id_scale
        rows.append(r)
    pin8 = pin_rows.reshape(pin_rows.shape[0], 441, 8)
    for e in sel_pin:
        for half in (0, 4):
            r = np.zeros((n_unknowns + 1, 4), dtype=object)
            r[:n_unknowns] = pin8[:, e, half:half + 4].astype(object)
            if r[:n_unknowns].any():
                rows.append(r)
    return np.stack(rows)


def exactify_y(rr: dict, n_unknowns: int, y_float: np.ndarray,
               denom_pow: int = 12) -> list:
    """Free columns <- rounded float values (rational component only);
    pivots by exact F4 back-substitution.  Returns 330 F4 4-tuples."""
    d = 10 ** denom_pow
    piv = set(rr["pivot_cols"])
    free_assign = {}
    for j in range(n_unknowns):
        if j not in piv:
            free_assign[j] = (Fraction(int(round(y_float[j] * d)), d),
                              Fraction(0), Fraction(0), Fraction(0))
    return Sol.f4_backsolve(rr, n_unknowns, free_assign)


def y_float_values(y_exact: list) -> np.ndarray:
    return np.array([core.f4_frac_value(t) for t in y_exact])


def f4_y_combo(y_num: np.ndarray, arrays_by_comp, out_comps: int = 4,
               table=None) -> list:
    """sum_a y_a (x) rows_a with y F4 (integer comps (n,4)) and rows given
    per F4-component as int64 arrays arrays_by_comp[c] (n, ...).  Returns
    list of object arrays per output component (length out_comps).
    table: (k, c) -> [(d, w)] multiplication table (defaults to F4xF4)."""
    from mub6_gw_exact_basis import core_f4_table
    if table is None:
        table = {(k, c): core_f4_table(k, c) for k in range(4)
                 for c in range(4)}
    shape = arrays_by_comp[0].shape[1:]
    out = [np.zeros(shape, dtype=object) for _ in range(out_comps)]
    n = y_num.shape[0]
    for k in range(4):
        nz = [a for a in range(n) if y_num[a, k]]
        if not nz:
            continue
        for c in range(len(arrays_by_comp)):
            acc = np.zeros(shape, dtype=object)
            used = False
            for a in nz:
                arr = arrays_by_comp[c][a]
                if arr.any():
                    acc += int(y_num[a, k]) * arr.astype(object)
                    used = True
            if not used:
                continue
            for d, w in table[(k, c)]:
                out[d] += w * acc
    return out


def y_to_int_comps(y_exact: list) -> tuple[np.ndarray, int]:
    """F4-Fraction tuples -> integer component matrix (n, 4) + common den."""
    import math
    d_y = 1
    for t in y_exact:
        for x in t:
            d_y = d_y * x.denominator // math.gcd(d_y, x.denominator)
    arr = np.zeros((len(y_exact), 4), dtype=object)
    for a, t in enumerate(y_exact):
        for k in range(4):
            arr[a, k] = int(t[k] * d_y)
    return arr, d_y
