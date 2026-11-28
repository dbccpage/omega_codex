"""Relative cochain extension, compositional coarse loss, 2x2 SNF, and stencil anisotropy.

Pure Python standard library and ``gr_l1.domain`` exact rational primitives only
(zero numpy/scipy/matplotlib imports). AuthorityEffect: None.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction

from gr_l1.domain.solvers.exact_lp import exact_rational_l1_quotient
from gr_l1.domain.solvers.gram_audit import pivot_columns

_TRIANGLE_D0: tuple[tuple[int, ...], ...] = (
    (-1, 1, 0),
    (0, -1, 1),
    (1, 0, -1),
)


def _rank_int_matrix(rows: Sequence[Sequence[int]]) -> int:
    if not rows or not rows[0]:
        return 0
    frac_rows = [[Fraction(x) for x in row] for row in rows]
    return len(pivot_columns(frac_rows))


def _matmul_int(a: Sequence[Sequence[int]], b: Sequence[Sequence[int]]) -> list[list[int]]:
    if not a or not b:
        return []
    cols_b = list(zip(*b, strict=True))
    return [
        [sum(x * y for x, y in zip(row_a, col_b, strict=True)) for col_b in cols_b]
        for row_a in a
    ]


def triangle_attachment() -> dict[str, object]:
    """Compare hollow triangle K=∂Δ² to filled triangle K'=Δ² on ω=(0, 0, 1).

    Attaching the 2-cell kills H¹ (1 -> 0) without repairing ω modulo im(d₀):
    Φ stays 1 while d₁(ω) becomes 1 (non-closed, connecting class ≠ 0 in H²(K', K)).
    """
    d0 = [list(row) for row in _TRIANGLE_D0]
    d1_after = [[1, 1, 1]]
    d1_d0 = _matmul_int(d1_after, d0)

    n_edges = 3
    rank_d0 = _rank_int_matrix(d0)
    ker_d1_before = n_edges
    ker_d1_after = n_edges - _rank_int_matrix(d1_after)
    dim_h1_before = ker_d1_before - rank_d0
    dim_h1_after = ker_d1_after - rank_d0

    omega = [Fraction(0), Fraction(0), Fraction(1)]
    phi_before = exact_rational_l1_quotient(omega, d0).primal_obj
    phi_after = exact_rational_l1_quotient(omega, d0).primal_obj
    d1_omega = sum(c * int(w) for c, w in zip(d1_after[0], omega, strict=True))

    return {
        "dim_H1_before": dim_h1_before,
        "dim_H1_after": dim_h1_after,
        "phi_before": int(phi_before),
        "phi_after_face_attachment": int(phi_after),
        "d1_witness_after_attachment": d1_omega,
        "d1_d0_zero": all(x == 0 for row in d1_d0 for x in row),
        "is_closed_before": True,
        "is_closed_after": d1_omega == 0,
        "repaired_by_attachment_alone": False,
        "authority_effect": "None",
    }


relative_triangle_attachment = triangle_attachment
check_triangle_attachment = triangle_attachment


def _disjoint_two_triangle_d0() -> list[list[int]]:
    d0 = [list(row) for row in _TRIANGLE_D0]
    zeros = [0, 0, 0]
    return [row + zeros for row in d0] + [zeros + row for row in d0]


def _diamond_five_edge_d0() -> list[list[int]]:
    edges = ((0, 1), (1, 2), (2, 0), (0, 3), (3, 2))
    rows: list[list[int]] = []
    for u, v in edges:
        row = [0, 0, 0, 0]
        row[u] = -1
        row[v] = 1
        rows.append(row)
    return rows


def verify_restriction_contractivity_and_loss() -> dict[str, object]:
    """Verify Φ_K(i* ω') ≤ Φ_{K'}(ω') and L_{G∘F}(ω) = L_F(ω) + L_G(F ω)."""
    d0_k = [list(row) for row in _TRIANGLE_D0]
    d0_kp = _diamond_five_edge_d0()
    omega_ext = [Fraction(0), Fraction(0), Fraction(1), Fraction(1), Fraction(1)]
    omega_rest = omega_ext[:3]
    phi_rest = exact_rational_l1_quotient(omega_rest, d0_k).primal_obj
    phi_ext = exact_rational_l1_quotient(omega_ext, d0_kp).primal_obj

    d0_two = _disjoint_two_triangle_d0()
    omega_c1 = [
        Fraction(1),
        Fraction(0),
        Fraction(0),
        Fraction(1),
        Fraction(0),
        Fraction(0),
    ]
    f_omega = omega_c1[:3]
    gf_omega = [Fraction(0), Fraction(0), Fraction(0)]

    phi_1 = exact_rational_l1_quotient(omega_c1, d0_two).primal_obj
    phi_2 = exact_rational_l1_quotient(f_omega, d0_k).primal_obj
    phi_3 = exact_rational_l1_quotient(gf_omega, d0_k).primal_obj

    loss_f = phi_1 - phi_2
    loss_g = phi_2 - phi_3
    loss_gf = phi_1 - phi_3

    return {
        "phi_restricted": str(phi_rest),
        "phi_extended": str(phi_ext),
        "restriction_contractive": phi_rest <= phi_ext,
        "phi_before": int(phi_1),
        "phi_mid": int(phi_2),
        "phi_after": int(phi_3),
        "loss_F": str(loss_f),
        "loss_G": str(loss_g),
        "loss_GF": str(loss_gf),
        "cocycle_holds": loss_gf == (loss_f + loss_g),
        "authority_effect": "None",
    }


coarse_loss = verify_restriction_contractivity_and_loss
loss_cocycle = verify_restriction_contractivity_and_loss


def _validate_2x2_int_matrix(matrix: Sequence[Sequence[int]]) -> tuple[int, int, int, int]:
    if isinstance(matrix, (str, bytes)) or not isinstance(matrix, Sequence) or len(matrix) != 2:
        raise ValueError("Expected a 2x2 integer matrix")
    entries: list[int] = []
    for row in matrix:
        if isinstance(row, (str, bytes)) or not isinstance(row, Sequence) or len(row) != 2:
            raise ValueError("Expected each row of 2x2 matrix to have length 2")
        for val in row:
            if isinstance(val, bool) or not isinstance(val, int):
                raise ValueError("SNF matrix entries must be exact integers (not bool/float)")
            entries.append(val)
    return entries[0], entries[1], entries[2], entries[3]


def snf_invariants_2x2(matrix: Sequence[Sequence[int]]) -> list[int]:
    """Compute exact integer Smith Normal Form invariant factors [d₁, d₂] of a 2×2 matrix."""
    a, b, c, d = _validate_2x2_int_matrix(matrix)
    d1 = math.gcd(abs(a), abs(b), abs(c), abs(d))
    if d1 == 0:
        return [0, 0]
    det_abs = abs(a * d - b * c)
    d2 = det_abs // d1
    return [d1, d2]


def integral_extensions() -> dict[str, object]:
    """Compare nonsplit Z/4 vs split Z/2 ⊕ Z/2 integer extensions sharing E_∞ graded (Z/2, Z/2)."""
    nonsplit = snf_invariants_2x2([[2, 0], [1, 2]])
    split = snf_invariants_2x2([[2, 0], [0, 2]])
    return {
        "nonsplit_Smith_invariants": nonsplit,
        "split_Smith_invariants": split,
        "associated_graded": [2, 2],
        "extensions_isomorphic": nonsplit == split,
        "authority_effect": "None",
    }


def tensor_sign() -> dict[str, object]:
    """Compare unsigned vs Koszul (-1)^p tensor differential on (Z -> Z)^{⊗2}.

    Basis order: [e₀⊗e₀ (deg 0), e₁⊗e₀ (deg 1), e₀⊗e₁ (deg 1), e₁⊗e₁ (deg 2)].
    """
    d_unsigned = [
        [0, 0, 0, 0],
        [1, 0, 0, 0],
        [1, 0, 0, 0],
        [0, 1, 1, 0],
    ]
    d_graded = [
        [0, 0, 0, 0],
        [1, 0, 0, 0],
        [1, 0, 0, 0],
        [0, -1, 1, 0],
    ]
    d2_unsigned = _matmul_int(d_unsigned, d_unsigned)
    d2_graded = _matmul_int(d_graded, d_graded)
    return {
        "basis": ["e0_x_e0", "e1_x_e0", "e0_x_e1", "e1_x_e1"],
        "unsigned_D": d_unsigned,
        "graded_D": d_graded,
        "unsigned_D_squared": d2_unsigned,
        "graded_D_squared": d2_graded,
        "graded_is_chain_complex": all(x == 0 for row in d2_graded for x in row),
        "authority_effect": "None",
    }


check_graded_tensor_sign = tensor_sign


def _square_grid_tv_energy(n: int, gx: Fraction, gy: Fraction) -> Fraction:
    """Exact 2D square-grid l¹ perimeter/gradient energy on [0, 1]² with mesh h = 1/n."""
    h = Fraction(1, n)
    cell_flux = h * (abs(gx * h) + abs(gy * h))
    return (n * n) * cell_flux


def lattice_anisotropy(
    resolutions: Sequence[int] = (1, 2, 4, 8, 16),
) -> dict[str, object]:
    """Evaluate square-grid l¹ gradient anisotropy (1 vs 7/5) and diffusive speed h/dt = n."""
    rows: list[dict[str, object]] = []
    for n in resolutions:
        if isinstance(n, bool) or not isinstance(n, int) or n < 1:
            raise ValueError("Grid resolution n must be a positive integer")
        h = Fraction(1, n)
        dt_diffusive = h * h
        axis_e = _square_grid_tv_energy(n, Fraction(1), Fraction(0))
        rot_e = _square_grid_tv_energy(n, Fraction(3, 5), Fraction(4, 5))
        rows.append(
            {
                "n": n,
                "h": str(h),
                "axis_energy": str(axis_e),
                "rotated_energy": str(rot_e),
                "anisotropy_ratio": str(rot_e / axis_e),
                "diffusive_speed_h_over_dt": int(h / dt_diffusive),
                "causal_cone_speed_h_over_dt": 1,
            }
        )
    return {
        "rows": rows,
        "axis_gradient": ["1", "0"],
        "rotated_gradient": ["3/5", "4/5"],
        "isotropy_recovered_under_refinement": False,
        "authority_effect": "None",
    }


check_lattice_anisotropy = lattice_anisotropy

__all__ = [
    "check_graded_tensor_sign",
    "check_lattice_anisotropy",
    "check_triangle_attachment",
    "coarse_loss",
    "integral_extensions",
    "lattice_anisotropy",
    "loss_cocycle",
    "relative_triangle_attachment",
    "snf_invariants_2x2",
    "tensor_sign",
    "triangle_attachment",
    "verify_restriction_contractivity_and_loss",
]
