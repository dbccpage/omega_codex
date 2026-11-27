"""Discrete L1 defect transport, exact integer path combinatorics, double-slit & CHSH ring models.

Decomposed and repaired from master_l1_derivation.py (execute_00 through execute_19):
- Fixes midpoint path-gluing suffix direction (-d_out -> d_out) and makes the turn-budget contract
  explicit ("at_most" vs "exact"), matching endpoint DP enumeration identically.
- Computes the exact Laurent constant term sum_k N_k^2 in integer arithmetic, distinguishes
  equal-sector path pairs from ordinary closed-path counts sum_k N_k, enforces an anti-aliased
  quadrature grid with a non-grid-aligned phase shift, and avoids float-int subtraction rounding.
- Treats non-normal S = [[1, 1], [0, 2]] strictly as a negative control against applying orthogonal
  spectral factorization to non-orthogonal eigenvectors while verifying ||R f||^2 = f^T S f = 11
  for the Cholesky factor R^T R = (S + S^T)/2.
- Validates individual channel transmission in the double-slit walk (refusing 0- or 1-slit cases)
  and weights incoherent single-slit mixtures by actual channel transmission mass.

AuthorityEffect: None.
"""

from __future__ import annotations

import cmath
import math
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from typing import Literal

import numpy as np

from .core import (
    DomainError,
    Err,
    GateStatus,
    LandauReceipt,
    Ok,
    Result,
    guard_finite_float,
    guard_int,
    guard_positive_float,
)

TurnBudgetMode = Literal["at_most", "exact"]


@dataclass(frozen=True, slots=True)
class SubdivisionHealingReceipt:
    """Receipt for 1D L1 zero-crossing midpoint subdivision healing (execute_00)."""

    initial_chain: tuple[float, ...]
    final_chain: tuple[float, ...]
    iterations: int
    initial_l1_tension: float
    final_l1_tension: float
    final_max_edge_tension: float
    l1_total_variation_conserved: bool
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, SubdivisionHealingReceipt):
            return False
        return (
            self.initial_chain,
            self.final_chain,
            self.iterations,
            self.initial_l1_tension,
            self.final_l1_tension,
            self.final_max_edge_tension,
            self.l1_total_variation_conserved,
            self.authority_effect,
        ) == (
            other.initial_chain,
            other.final_chain,
            other.iterations,
            other.initial_l1_tension,
            other.final_l1_tension,
            other.final_max_edge_tension,
            other.l1_total_variation_conserved,
            other.authority_effect,
        )


def _validate_healing_inputs(
    s_left: object, s_right: object, edge_tolerance: object, max_iterations: object
) -> Result[tuple[float, float, float, int], DomainError]:
    l_res = guard_finite_float(s_left, "s_left")
    if isinstance(l_res, Err):
        return l_res
    r_res = guard_finite_float(s_right, "s_right")
    if isinstance(r_res, Err):
        return r_res
    tol_res = guard_positive_float(edge_tolerance, "edge_tolerance")
    if isinstance(tol_res, Err):
        return tol_res
    it_res = guard_int(max_iterations, "max_iterations", min_val=0)
    if isinstance(it_res, Err):
        return it_res
    return Ok((l_res.value, r_res.value, tol_res.value, it_res.value))


def heal_1d_obstruction(
    s_left: float = 1.0,
    s_right: float = -1.0,
    edge_tolerance: float = 1.0,
    max_iterations: int = 16,
) -> Result[SubdivisionHealingReceipt, DomainError]:
    """Subdivide edges exceeding edge_tolerance via midpoint interpolation (execute_00)."""
    val_res = _validate_healing_inputs(s_left, s_right, edge_tolerance, max_iterations)
    if isinstance(val_res, Err):
        return val_res
    sl, sr, tol, max_it = val_res.value

    chain = [sl, sr]
    init_l1 = sum(abs(chain[i + 1] - chain[i]) for i in range(len(chain) - 1))
    iterations = 0

    for _ in range(max_it):
        tears = [
            i for i in range(len(chain) - 1) if abs(chain[i + 1] - chain[i]) > tol
        ]
        if not tears:
            break
        iterations += 1
        tear_set = set(tears)
        nxt: list[float] = []
        for i in range(len(chain) - 1):
            nxt.append(chain[i])
            if i in tear_set:
                nxt.append(0.5 * (chain[i] + chain[i + 1]))
        nxt.append(chain[-1])
        chain = nxt

    final_l1 = sum(abs(chain[i + 1] - chain[i]) for i in range(len(chain) - 1))
    max_edge = max(abs(chain[i + 1] - chain[i]) for i in range(len(chain) - 1))
    return Ok(
        SubdivisionHealingReceipt(
            initial_chain=(sl, sr),
            final_chain=tuple(chain),
            iterations=iterations,
            initial_l1_tension=init_l1,
            final_l1_tension=final_l1,
            final_max_edge_tension=max_edge,
            l1_total_variation_conserved=abs(init_l1 - final_l1) < 1e-12,
        )
    )


@dataclass(frozen=True, slots=True)
class CombinatorialBornReceipt:
    """Receipt for integer path gluing, Parseval sector-pair identity, and spectral controls."""

    steps: int
    max_turns: int
    turn_budget_mode: TurnBudgetMode
    glued_closed_path_count: int
    at_most_budget_closed_paths: int
    exact_budget_closed_paths: int
    gluing_matches_endpoint_dp: bool
    distinct_factorization_ratios: int
    classical_marginals_non_factorizable: bool
    quadrature_samples: int
    parseval_l1_norm_value: float
    parseval_l2_norm_value: float
    parseval_l4_norm_value: float
    equal_sector_pair_count: int
    laurent_constant_term_matches_sector_pairs: bool
    quadratic_matches_sector_pair_count: bool
    haar_gauge_shift_invariant: bool
    naive_nonorthogonal_eigenvector_factorization_fails: bool
    symmetrized_cholesky_norm_matches_quadratic_form: bool
    phase_promotion_postulated: bool = True
    quadratic_contraction_postulated: bool = True
    born_rule_derived: bool = False
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, CombinatorialBornReceipt):
            return False
        return (
            self.steps,
            self.max_turns,
            self.turn_budget_mode,
            self.glued_closed_path_count,
            self.at_most_budget_closed_paths,
            self.exact_budget_closed_paths,
            self.gluing_matches_endpoint_dp,
            self.distinct_factorization_ratios,
            self.classical_marginals_non_factorizable,
            self.quadrature_samples,
            self.parseval_l1_norm_value,
            self.parseval_l2_norm_value,
            self.parseval_l4_norm_value,
            self.equal_sector_pair_count,
            self.laurent_constant_term_matches_sector_pairs,
            self.quadratic_matches_sector_pair_count,
            self.haar_gauge_shift_invariant,
            self.naive_nonorthogonal_eigenvector_factorization_fails,
            self.symmetrized_cholesky_norm_matches_quadratic_form,
            self.phase_promotion_postulated,
            self.quadratic_contraction_postulated,
            self.born_rule_derived,
            self.authority_effect,
        ) == (
            other.steps,
            other.max_turns,
            other.turn_budget_mode,
            other.glued_closed_path_count,
            other.at_most_budget_closed_paths,
            other.exact_budget_closed_paths,
            other.gluing_matches_endpoint_dp,
            other.distinct_factorization_ratios,
            other.classical_marginals_non_factorizable,
            other.quadrature_samples,
            other.parseval_l1_norm_value,
            other.parseval_l2_norm_value,
            other.parseval_l4_norm_value,
            other.equal_sector_pair_count,
            other.laurent_constant_term_matches_sector_pairs,
            other.quadratic_matches_sector_pair_count,
            other.haar_gauge_shift_invariant,
            other.naive_nonorthogonal_eigenvector_factorization_fails,
            other.symmetrized_cholesky_norm_matches_quadratic_form,
            other.phase_promotion_postulated,
            other.quadratic_contraction_postulated,
            other.born_rule_derived,
            other.authority_effect,
        )


def expand_integer_turn_paths(
    steps: int, max_turns: int
) -> list[dict[tuple[int, int, int], int]]:
    """Count exact integer 1D paths B[t][(x, d_in, k_turns)] with <= max_turns reversals."""
    table: list[dict[tuple[int, int, int], int]] = [{} for _ in range(steps + 1)]
    table[0][(0, 0, 0)] = 1
    for t in range(steps):
        nxt: dict[tuple[int, int, int], int] = {}
        for (x, d_in, k), count in table[t].items():
            for step_dir in (1, -1):
                turn = 1 if (d_in != 0 and d_in != step_dir) else 0
                k_new = k + turn
                if k_new <= max_turns:
                    key = (x + step_dir, step_dir, k_new)
                    nxt[key] = nxt.get(key, 0) + count
        table[t + 1] = nxt
    return table


def _suffix_turn_sum(
    rem_table: dict[tuple[int, int, int], int],
    target_x: int,
    first_suffix_dir: int,
    rem_budget: int,
    mode: TurnBudgetMode,
) -> int:
    if rem_budget < 0:
        return 0
    if mode == "exact":
        return rem_table.get((target_x, first_suffix_dir, rem_budget), 0)
    return sum(
        rem_table.get((target_x, first_suffix_dir, kb), 0)
        for kb in range(rem_budget + 1)
    )


def count_constrained_overlaps(
    table: list[dict[tuple[int, int, int], int]],
    steps: int,
    max_turns: int,
    *,
    mode: TurnBudgetMode = "at_most",
) -> tuple[int, set[Fraction]]:
    """Glue prefix and time-reversed suffix paths of length steps // 2 and steps - steps // 2.

    Reversing suffix (s_1, ..., s_{t_rem}) gives a path of displacement -x whose final step is
    s_1 = d_out (not -d_out) with identical internal turn count kb.
    """
    t_slice = steps // 2
    t_rem = steps - t_slice
    xs = sorted({state[0] for state in table[t_slice]})
    sigmas: dict[int, int] = {}
    margins: dict[int, int] = {}
    total_valid = 0

    for x in xs:
        sigma_x = 0
        nf_tot = 0
        for (xf, d_in, kf), count_f in table[t_slice].items():
            if xf != x:
                continue
            nf_tot += count_f
            for d_out in (1, -1):
                turn_at_x = 1 if (d_in != 0 and d_in != d_out) else 0
                rem_budget = max_turns - kf - turn_at_x
                sigma_x += count_f * _suffix_turn_sum(
                    table[t_rem], -x, d_out, rem_budget, mode
                )
        sigmas[x] = sigma_x
        margins[x] = nf_tot
        total_valid += sigma_x

    ratios: set[Fraction] = set()
    for x in xs:
        prod = margins.get(x, 0) * margins.get(-x, 0)
        if sigmas[x] > 0 and prod > 0:
            ratios.add(Fraction(sigmas[x], prod))
    return total_valid, ratios


def _exact_laurent_constant_term(sector_counts: dict[int, int]) -> int:
    """Compute constant coefficient of P(z) * P(z^-1) in exact integer arithmetic."""
    laurent: dict[int, int] = defaultdict(int)
    for k1, c1 in sector_counts.items():
        for k2, c2 in sector_counts.items():
            laurent[k1 - k2] += c1 * c2
    return laurent[0]


def _evaluate_nonnormal_spectral_controls() -> tuple[bool, bool]:
    """Contrast naive non-orthogonal eigenvector formula against exact symmetrized Cholesky."""
    f_vec = np.array([1.0, 2.0])
    s_non_normal = np.array([[1.0, 1.0], [0.0, 2.0]])
    quad_true = float(f_vec @ s_non_normal @ f_vec)  # 11.0

    # Invalid orthogonal-formula substitution using non-orthogonal eigenvectors
    u_eig = np.array([[1.0, 1.0], [0.0, 1.0]])
    d_sqrt = np.diag([1.0, math.sqrt(2.0)])
    psi_naive = d_sqrt @ u_eig.T @ f_vec
    naive_val = float(np.sum(np.abs(psi_naive) ** 2))  # 19.0

    # Valid symmetric-part Cholesky factorization A = (S + S^T)/2 = R^T R
    a_sym = 0.5 * (s_non_normal + s_non_normal.T)
    r_chol = np.linalg.cholesky(a_sym).T
    chol_val = float(np.sum(np.abs(r_chol @ f_vec) ** 2))  # 11.0
    return (abs(naive_val - quad_true) > 1.0, abs(chol_val - quad_true) < 1e-12)


def _fraction_close(observed_float: float, exact_int: int, rel_tol: Fraction) -> bool:
    """Compare a float against an arbitrary-precision int without float-int rounding loss."""
    if not math.isfinite(observed_float):
        return False
    diff = abs(Fraction(observed_float) - Fraction(exact_int))
    scale = max(Fraction(1, 1), Fraction(abs(exact_int)))
    return diff <= rel_tol * scale


def verify_combinatorial_fourier_born(
    steps: int = 20,
    max_turns: int = 10,
    *,
    turn_budget_mode: TurnBudgetMode = "at_most",
) -> Result[CombinatorialBornReceipt, DomainError]:
    """Run exact integer turn-defect combinatorics, Laurent Parseval, and spectral controls."""
    chk_s = guard_int(steps, "steps", min_val=2)
    if isinstance(chk_s, Err):
        return chk_s
    chk_k = guard_int(max_turns, "max_turns", min_val=0)
    if isinstance(chk_k, Err):
        return chk_k
    if turn_budget_mode not in ("at_most", "exact"):
        return Err(
            DomainError("INVALID_BUDGET_MODE", f"Unsupported mode {turn_budget_mode!r}"),
            refusal=True,
        )

    table = expand_integer_turn_paths(steps, max_turns)
    glued_at_most, ratios_at_most = count_constrained_overlaps(
        table, steps, max_turns, mode="at_most"
    )
    glued_exact, ratios_exact = count_constrained_overlaps(
        table, steps, max_turns, mode="exact"
    )
    glued_sel = glued_at_most if turn_budget_mode == "at_most" else glued_exact
    ratios = ratios_at_most if turn_budget_mode == "at_most" else ratios_exact

    defect_counts_at_0: dict[int, int] = defaultdict(int)
    for (xf, _, k), cnt in table[steps].items():
        if xf == 0:
            defect_counts_at_0[k] += cnt

    dp_at_most = sum(defect_counts_at_0.values())
    dp_exact = defect_counts_at_0.get(max_turns, 0)
    gluing_ok = (glued_at_most == dp_at_most) and (glued_exact == dp_exact)

    v_pair_exact = sum(c * c for c in defect_counts_at_0.values())
    c0_laurent = _exact_laurent_constant_term(defect_counts_at_0)

    # Anti-aliased uniform grid for harmonics up to degree 4 * max_turns
    n_quad = max(512, 4 * max_turns + 16)
    alphas = np.linspace(-math.pi, math.pi, n_quad, endpoint=False)
    psi_vals = np.zeros(n_quad, dtype=complex)
    for k, c in defect_counts_at_0.items():
        psi_vals += float(c) * np.exp(1j * alphas * k)

    v_l1 = float(np.mean(np.abs(psi_vals)))
    v_l2 = float(np.mean(np.abs(psi_vals) ** 2))
    v_l4 = float(np.mean(np.abs(psi_vals) ** 4))

    # Non-grid-aligned shift (not an integer multiple of 2*pi / n_quad)
    shifted_alphas = alphas + 0.371298451
    psi_shifted = np.zeros(n_quad, dtype=complex)
    for k, c in defect_counts_at_0.items():
        psi_shifted += float(c) * np.exp(1j * shifted_alphas * k)
    v_l2_shifted = float(np.mean(np.abs(psi_shifted) ** 2))

    rel_tol = Fraction(1, 10**11)
    l2_matches = _fraction_close(v_l2, v_pair_exact, rel_tol)
    shift_ok = _fraction_close(v_l2_shifted, v_pair_exact, rel_tol)
    naive_fails, chol_ok = _evaluate_nonnormal_spectral_controls()

    return Ok(
        CombinatorialBornReceipt(
            steps=steps,
            max_turns=max_turns,
            turn_budget_mode=turn_budget_mode,
            glued_closed_path_count=glued_sel,
            at_most_budget_closed_paths=dp_at_most,
            exact_budget_closed_paths=dp_exact,
            gluing_matches_endpoint_dp=gluing_ok,
            distinct_factorization_ratios=len(ratios),
            classical_marginals_non_factorizable=len(ratios) > 1,
            quadrature_samples=n_quad,
            parseval_l1_norm_value=v_l1,
            parseval_l2_norm_value=v_l2,
            parseval_l4_norm_value=v_l4,
            equal_sector_pair_count=v_pair_exact,
            laurent_constant_term_matches_sector_pairs=(c0_laurent == v_pair_exact),
            quadratic_matches_sector_pair_count=l2_matches,
            haar_gauge_shift_invariant=shift_ok,
            naive_nonorthogonal_eigenvector_factorization_fails=naive_fails,
            symmetrized_cholesky_norm_matches_quadratic_form=chol_ok,
        )
    )


@dataclass(frozen=True, slots=True)
class DoubleSlitWalkReceipt:
    """Receipt for 1D turn-phase double-slit walk and Turns == Straights (execute_17..18)."""

    t_total: int
    t_slits: int
    slits: tuple[int, int]
    alpha: float
    left_slit_raw_weight: float
    right_slit_raw_weight: float
    both_slits_raw_weight: float
    max_constructive_delta: float
    max_destructive_delta: float
    turns_vs_straights_max_diff: float
    alpha_zero_vs_alpha_diff: float
    coin_is_unitary_at_alpha: bool
    turns_straights_conjugate_up_to_global_phase: bool = True
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, DoubleSlitWalkReceipt):
            return False
        return (
            self.t_total,
            self.t_slits,
            self.slits,
            self.alpha,
            self.left_slit_raw_weight,
            self.right_slit_raw_weight,
            self.both_slits_raw_weight,
            self.max_constructive_delta,
            self.max_destructive_delta,
            self.turns_vs_straights_max_diff,
            self.alpha_zero_vs_alpha_diff,
            self.coin_is_unitary_at_alpha,
            self.turns_straights_conjugate_up_to_global_phase,
            self.authority_effect,
        ) == (
            other.t_total,
            other.t_slits,
            other.slits,
            other.alpha,
            other.left_slit_raw_weight,
            other.right_slit_raw_weight,
            other.both_slits_raw_weight,
            other.max_constructive_delta,
            other.max_destructive_delta,
            other.turns_vs_straights_max_diff,
            other.alpha_zero_vs_alpha_diff,
            other.coin_is_unitary_at_alpha,
            other.turns_straights_conjugate_up_to_global_phase,
            other.authority_effect,
        )


def _evolve_slit_amplitudes(
    t_total: int,
    t_slits: int,
    slits: tuple[int, ...],
    alpha: float,
    mode: str = "turns",
) -> dict[int, complex]:
    state: dict[tuple[int, int | None], complex] = {(0, None): complex(1.0, 0.0)}
    slit_set = set(slits)
    for t in range(1, t_total + 1):
        nxt: dict[tuple[int, int | None], complex] = defaultdict(complex)
        for (x, last_dir), amp in state.items():
            for new_dir in (1, -1):
                if mode == "turns":
                    cond = 1 if (last_dir is not None and last_dir != new_dir) else 0
                elif mode == "straights":
                    cond = 1 if (last_dir is not None and last_dir == new_dir) else 0
                else:
                    cond = 0
                nxt[(x + new_dir, new_dir)] += amp * cmath.exp(1j * alpha * cond)
        if t == t_slits:
            nxt = defaultdict(complex, {k: v for k, v in nxt.items() if k[0] in slit_set})
        state = nxt

    psi: dict[int, complex] = defaultdict(complex)
    for (x, _), amp in state.items():
        psi[x] += amp
    return dict(psi)


def _normalize_intensity(psi: dict[int, complex]) -> tuple[float, dict[int, float]]:
    weight = sum(abs(a) ** 2 for a in psi.values())
    if weight <= 1e-15:
        return (0.0, {})
    return (weight, {x: (abs(a) ** 2) / weight for x, a in psi.items()})


def _validate_slit_inputs(
    t_total: object, t_slits: object, slits: tuple[int, int], alpha: object
) -> Result[tuple[int, int, tuple[int, int], float], DomainError]:
    tot_res = guard_int(t_total, "t_total", min_val=2)
    if isinstance(tot_res, Err):
        return tot_res
    sl_res = guard_int(t_slits, "t_slits", min_val=1)
    if isinstance(sl_res, Err):
        return sl_res
    if sl_res.value >= tot_res.value:
        return Err(
            DomainError("INVALID_SLIT_TIME", "Require 0 < t_slits < t_total"),
            refusal=True,
        )
    if len(slits) != 2:
        return Err(DomainError("INVALID_SLITS", "Require exactly two slits"), refusal=True)
    s0 = guard_int(slits[0], "slits[0]")
    if isinstance(s0, Err):
        return s0
    s1 = guard_int(slits[1], "slits[1]")
    if isinstance(s1, Err):
        return s1
    if s0.value == s1.value:
        return Err(DomainError("DUPLICATE_SLITS", "Slit positions must be distinct"), refusal=True)
    a_res = guard_finite_float(alpha, "alpha")
    if isinstance(a_res, Err):
        return a_res
    return Ok((tot_res.value, sl_res.value, (s0.value, s1.value), a_res.value))


def evaluate_double_slit_walk(
    t_total: int = 40,
    t_slits: int = 20,
    slits: tuple[int, int] = (-6, 6),
    alpha: float = math.pi / 2.0,
) -> Result[DoubleSlitWalkReceipt, DomainError]:
    """Evaluate coherent double-slit vs transmission-weighted single-slit baseline."""
    val_res = _validate_slit_inputs(t_total, t_slits, slits, alpha)
    if isinstance(val_res, Err):
        return val_res
    tt, ts, sl_pair, a_val = val_res.value

    psi_both = _evolve_slit_amplitudes(tt, ts, sl_pair, a_val, "turns")
    psi_left = _evolve_slit_amplitudes(tt, ts, (sl_pair[0],), a_val, "turns")
    psi_right = _evolve_slit_amplitudes(tt, ts, (sl_pair[1],), a_val, "turns")
    psi_straights = _evolve_slit_amplitudes(tt, ts, sl_pair, a_val, "straights")
    psi_zero = _evolve_slit_amplitudes(tt, ts, sl_pair, 0.0, "turns")

    w_both, p_both = _normalize_intensity(psi_both)
    w_left, p_left = _normalize_intensity(psi_left)
    w_right, p_right = _normalize_intensity(psi_right)
    _, p_straights = _normalize_intensity(psi_straights)
    _, p_zero = _normalize_intensity(psi_zero)

    if w_left <= 1e-15 or w_right <= 1e-15 or w_both <= 1e-15:
        return Err(
            DomainError(
                "UNREACHABLE_SLIT_CHANNEL",
                f"Both slits must transmit at t={ts}; got weights ({w_left:.2e}, {w_right:.2e})",
            ),
            refusal=True,
        )

    w_inc = w_left + w_right
    wl_frac, wr_frac = w_left / w_inc, w_right / w_inc
    xs = sorted(set(p_both) | set(p_left) | set(p_right))
    deltas = [
        p_both.get(x, 0.0) - (wl_frac * p_left.get(x, 0.0) + wr_frac * p_right.get(x, 0.0))
        for x in xs
    ]
    ts_diff = max(
        abs(p_both.get(x, 0.0) - p_straights.get(x, 0.0))
        for x in set(p_both) | set(p_straights)
    )
    z_diff = max(
        abs(p_both.get(x, 0.0) - p_zero.get(x, 0.0)) for x in set(p_both) | set(p_zero)
    )

    return Ok(
        DoubleSlitWalkReceipt(
            t_total=tt,
            t_slits=ts,
            slits=sl_pair,
            alpha=a_val,
            left_slit_raw_weight=w_left,
            right_slit_raw_weight=w_right,
            both_slits_raw_weight=w_both,
            max_constructive_delta=max(deltas),
            max_destructive_delta=min(deltas),
            turns_vs_straights_max_diff=ts_diff,
            alpha_zero_vs_alpha_diff=z_diff,
            coin_is_unitary_at_alpha=abs(math.cos(a_val)) <= 1e-12,
        )
    )


@dataclass(frozen=True, slots=True)
class FrustratedRingChshReceipt:
    """Receipt for odd-ring minimum L1 frustration and imported-cosine CHSH scaling."""

    ring_sizes: tuple[int, ...]
    l1_coboundary_norms: tuple[float, ...]
    chsh_values: tuple[float, ...]
    tsirelson_deviations: tuple[float, ...]
    monotone_increasing: bool
    all_violate_classical_2: bool
    converges_as_one_over_n: bool
    cosine_correlator_imported: bool = True
    two_wall_variation_not_odd_ring_specific: bool = True
    one_over_n_built_into_ansatz: bool = True
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, FrustratedRingChshReceipt):
            return False
        return (
            self.ring_sizes,
            self.l1_coboundary_norms,
            self.chsh_values,
            self.tsirelson_deviations,
            self.monotone_increasing,
            self.all_violate_classical_2,
            self.converges_as_one_over_n,
            self.cosine_correlator_imported,
            self.two_wall_variation_not_odd_ring_specific,
            self.one_over_n_built_into_ansatz,
            self.authority_effect,
        ) == (
            other.ring_sizes,
            other.l1_coboundary_norms,
            other.chsh_values,
            other.tsirelson_deviations,
            other.monotone_increasing,
            other.all_violate_classical_2,
            other.converges_as_one_over_n,
            other.cosine_correlator_imported,
            other.two_wall_variation_not_odd_ring_specific,
            other.one_over_n_built_into_ansatz,
            other.authority_effect,
        )


def evaluate_frustrated_ring_chsh(
    ring_sizes: tuple[int, ...] = (5, 7, 9, 15, 31, 101, 501),
) -> Result[FrustratedRingChshReceipt, DomainError]:
    """Evaluate single-defect ||delta s||_1 = 4 on odd rings and ansatz CHSH scaling."""
    if not ring_sizes:
        return Err(DomainError("EMPTY_RING_SIZES", "ring_sizes must be non-empty"), refusal=True)
    for n in ring_sizes:
        chk = guard_int(n, "ring_size", min_val=3)
        if isinstance(chk, Err):
            return chk
        if n % 2 == 0:
            return Err(
                DomainError("EVEN_RING_NOT_FRUSTRATED", f"Ring size N={n} must be odd"),
                refusal=True,
            )

    tsirelson = 2.0 * math.sqrt(2.0)
    norms: list[float] = []
    chshs: list[float] = []
    devs: list[float] = []

    for n in ring_sizes:
        sec = [1.0] * (n - 1) + [-1.0]
        l1_norm = sum(abs(sec[(i + 1) % n] - sec[i]) for i in range(n))
        n_walls = l1_norm / 2.0
        correction = n_walls / (n * math.pi)
        s_val = tsirelson * (1.0 - correction)
        norms.append(l1_norm)
        chshs.append(s_val)
        devs.append(abs(tsirelson - s_val))

    monotone = all(chshs[i + 1] >= chshs[i] - 1e-12 for i in range(len(chshs) - 1))
    scaled = [n * d for n, d in zip(ring_sizes, devs, strict=True)]
    mean_scaled = sum(scaled) / len(scaled)
    one_over_n = all(abs(s - mean_scaled) / mean_scaled < 1e-9 for s in scaled)

    return Ok(
        FrustratedRingChshReceipt(
            ring_sizes=ring_sizes,
            l1_coboundary_norms=tuple(norms),
            chsh_values=tuple(chshs),
            tsirelson_deviations=tuple(devs),
            monotone_increasing=monotone,
            all_violate_classical_2=all(c > 2.0 for c in chshs),
            converges_as_one_over_n=one_over_n,
        )
    )


def landau_combinatorics_receipt(
    receipt: CombinatorialBornReceipt | None = None,
    *,
    rel_tol: float = 1e-11,
) -> LandauReceipt:
    """Audit CombinatorialBornReceipt for exact path gluing and Laurent Parseval identity."""
    target = receipt
    if target is None:
        res = verify_combinatorial_fourier_born()
        if isinstance(res, Ok):
            target = res.value

    if target is None:
        return LandauReceipt(
            claim_id="COMB-FOURIER-BORN-001",
            invariant="Midpoint path gluing matches DP; Laurent C_0 = sum_k N_k^2",
            boundary="Finite 1D turn-constrained paths and postulated phase polynomial P(e^{ia})",
            witness="verify_combinatorial_fourier_born returned Err",
            falsifier="Reversed suffix sign (-d_out) or aliased quadrature grid",
            status="FAIL",
            passed=False,
            observations_checked=1,
            observed_value=None,
            tolerance=rel_tol,
            evidence_kind="hybrid_exact_and_numerical",
            input_summary="verify_combinatorial_fourier_born failed",
            assumptions=("Phase promotion and quadratic contraction are postulated",),
        )

    rel_err = float(
        abs(Fraction(target.parseval_l2_norm_value) - Fraction(target.equal_sector_pair_count))
        / max(Fraction(1, 1), Fraction(target.equal_sector_pair_count))
    )
    ok = (
        target.gluing_matches_endpoint_dp
        and target.classical_marginals_non_factorizable
        and target.laurent_constant_term_matches_sector_pairs
        and target.quadratic_matches_sector_pair_count
        and target.haar_gauge_shift_invariant
        and target.naive_nonorthogonal_eigenvector_factorization_fails
        and target.symmetrized_cholesky_norm_matches_quadratic_form
        and not target.born_rule_derived
    )
    status: GateStatus = "PASS" if ok else "FAIL"
    return LandauReceipt(
        claim_id="COMB-FOURIER-BORN-001",
        invariant=(
            "Glued midpoint turn counts match endpoint DP; "
            "(1/2pi) int |P(e^{ia})|^2 da = C_0(P*P^*) = sum_k N_k^2 (sector-pair count)"
        ),
        boundary=(
            "Exact integer turn-defect path counts N_k on a finite 1D lattice with postulated "
            "phase polynomial P; non-normal control tests eigenvector orthogonality, not Born"
        ),
        witness=(
            f"at_most={target.at_most_budget_closed_paths}, "
            f"exact={target.exact_budget_closed_paths}, "
            f"sector_pairs={target.equal_sector_pair_count}, rel_err={rel_err:.3e}"
        ),
        falsifier=(
            "Suffix lookup -d_out misses ++--/--++ at (4,1); naive non-orthogonal eigenvectors "
            "give 19 != 11 while Cholesky R^T R = (S+S^T)/2 gives ||Rf||^2 = 11"
        ),
        status=status,
        passed=(status == "PASS"),
        observations_checked=5,
        observed_value=rel_err,
        tolerance=rel_tol,
        evidence_kind="hybrid_exact_and_numerical",
        input_summary=(
            f"steps={target.steps}, max_turns={target.max_turns}, "
            f"mode={target.turn_budget_mode}, n_quad={target.quadrature_samples}"
        ),
        assumptions=(
            "Phase promotion N_k -> N_k e^{ik alpha} and quadratic contraction are postulated",
            "sum_k N_k^2 counts equal-turn-sector path pairs, distinct from sum_k N_k closed paths",
        ),
    )


__all__ = [
    "CombinatorialBornReceipt",
    "DoubleSlitWalkReceipt",
    "FrustratedRingChshReceipt",
    "SubdivisionHealingReceipt",
    "TurnBudgetMode",
    "count_constrained_overlaps",
    "evaluate_double_slit_walk",
    "evaluate_frustrated_ring_chsh",
    "expand_integer_turn_paths",
    "heal_1d_obstruction",
    "landau_combinatorics_receipt",
    "verify_combinatorial_fourier_born",
]
