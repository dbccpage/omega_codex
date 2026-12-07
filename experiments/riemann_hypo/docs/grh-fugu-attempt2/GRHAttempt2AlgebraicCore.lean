/-
Hermetic Core Lean v4.33.0 (`import Init` only) verification of the exact
algebraic identities and obstruction inequalities from GRH Attempts 1 & 2.
Zero `sorry`, zero custom axioms.
-/
import Init

namespace GRHAttempt2Core

/-- Attempt 1A Mobius unit-disk numerator identity over `Int` (clearing common denominators):
    (s + x - d)^2 + t^2 - ((s - x)^2 + t^2) = (2*x - d)*(2*s - d). -/
theorem mobius_unit_disk_int (x s t d : Int) :
    ((s + x - d) * (s + x - d) + t * t) - ((s - x) * (s - x) + t * t) =
      (2 * x - d) * (2 * s - d) := by
  grind

/-- Attempt 1B Corollary 3 exact algebraic falsification (general + witness at a = 1/5, delta = 1/4):
    order-0 numerator vanishes, while order-1 numerator = -2*d^2 != 0 (at 1/5 -> -50)
    and shifted fraction (1/(delta-a) + 1/(delta+a)) has numerator 2*delta and denom delta^2 - a^2
    (at delta = 1/4, a = 1/5 -> 200 / 9). -/
theorem attempt1b_corollary3_falsifier_general (a delta : Int) :
    (-a + a = 0) ∧
    ((delta + a) + (delta - a) = 2 * delta) ∧
    ((delta - a) * (delta + a) = delta * delta - a * a) := by
  grind

theorem attempt1b_corollary3_witness_a1_5_delta1_4 :
    let a_num : Int := 1
    let a_den : Int := 5
    let d_num : Int := 1
    let d_den : Int := 4
    -- Order-0: 1/(-a) + 1/a = (-5) + 5 = 0
    ((-a_den) + a_den = 0) ∧
    -- Order-1: -1/(-a)^2 - 1/a^2 = -2 * 5^2 = -50 != 0
    (-(a_den * a_den) - (a_den * a_den) = -50) ∧
    -- Shifted: 1/(1/4 - 1/5) + 1/(1/4 + 1/5) = (2 * (1/4)) / ((1/4)^2 - (1/5)^2) = 200 / 9
    (2 * d_num * d_den * (a_den * a_den) = 200) ∧
    ((d_num * a_den) * (d_num * a_den) - (a_num * d_den) * (a_num * d_den) = 9) := by
  decide

private theorem int_sq_nonneg (q : Int) : 0 ≤ q * q := by
  cases Int.le_total 0 q with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -q := by omega
    have hm : 0 ≤ (-q) * (-q) := Int.mul_nonneg hn hn
    grind

/-- Attempt 2A Amplification Scaling Barrier (Eq. 49):
    For Q >= 0, N >= 0, and 0 < K <= R (cleared denominators: K * N <= Q^2 + N * R),
    standard large-sieve amplification never lowers the squared bound below N. -/
theorem amplification_support_gain_invariance (Q N K R : Int)
    (hN : 0 ≤ N) (_hK : 0 < K) (hKR : K ≤ R) :
    K * N ≤ Q * Q + N * R := by
  have hQ : 0 ≤ Q * Q := int_sq_nonneg Q
  have hNR : K * N ≤ R * N := Int.mul_le_mul_of_nonneg_right hKR hN
  grind

/-- Attempt 2A Paired Signed-Energy Tautology (Section VI):
    Summing (2 Re rho - 1) * E over functional-equation pairs (1/2 + a, 1/2 - a)
    with equal modal energy E vanishes identically for every a (including a != 0). -/
theorem paired_signed_energy_tautology (a E : Int) :
    (2 * a) * E + (2 * (-a)) * E = 0 := by
  grind

/-- Attempt 2B Mechanism 1 Principal Pole Dominance Gap:
    For any zero with Re rho = b/d < 1 (d > 0, b < d), 1/2 > b/d - 1/2,
    cleared as 2*b - d < d. -/
theorem principal_pole_dominates_strip_zero (b d : Int) (hbd : b < d) :
    2 * b - d < d := by
  grind

/-- Attempt 2B Mechanism 2A Maass-Selberg Off-Axis Eigenvalue Imaginary Part:
    With s_0 = (beta + i*gamma)/2, cleared by 4:
    Im(4 * s_0 * (1 - s_0)) = gamma * (2 - beta) - beta * gamma = 2 * gamma * (1 - beta). -/
theorem maass_selberg_im_eigenvalue_int (beta gamma d : Int) :
    gamma * (2 * d - beta) - beta * gamma = 2 * gamma * (d - beta) := by
  grind

/-- On the critical line beta = d/2 (i.e. 2*beta = d), Im(4 * s_0 * (1 - s_0)) = gamma * d,
    which is nonzero whenever gamma != 0 and d > 0. -/
theorem maass_selberg_critical_line_nonzero (beta gamma d : Int)
    (hcrit : 2 * beta = d) (hg : gamma ≠ 0) (hd : 0 < d) :
    gamma * (2 * d - beta) - beta * gamma ≠ 0 := by
  have h1 : gamma * (2 * d - beta) - beta * gamma = gamma * d := by grind
  rw [h1]
  exact Int.mul_ne_zero hg (Int.ne_of_gt hd)

/-- Attempt 2B Mechanism 2B Twisted Beurling-Nyman Distance Force:
    If (2*sigma - d) * c <= r^2 * dist^2 (cleared denominator form) and dist = 0, c > 0,
    then 2*sigma <= d (i.e. sigma/d <= 1/2). -/
theorem bn_zero_distance_forces_half (sigma d c r dist : Int)
    (hc : 0 < c) (hbound : (2 * sigma - d) * c ≤ r * r * dist * dist) (hdist : dist = 0) :
    2 * sigma ≤ d := by
  subst hdist
  have h0 : (2 * sigma - d) * c ≤ 0 := by grind
  cases Int.le_total (2 * sigma - d) 0 with
  | inl hle => omega
  | inr hge =>
    cases Int.lt_or_eq_of_le hge with
    | inl hpos =>
      have hmul : 0 < (2 * sigma - d) * c := Int.mul_pos hpos hc
      omega
    | inr heq => omega

#print axioms mobius_unit_disk_int
#print axioms attempt1b_corollary3_falsifier_general
#print axioms attempt1b_corollary3_witness_a1_5_delta1_4
#print axioms amplification_support_gain_invariance
#print axioms paired_signed_energy_tautology
#print axioms principal_pole_dominates_strip_zero
#print axioms maass_selberg_im_eigenvalue_int
#print axioms maass_selberg_critical_line_nonzero
#print axioms bn_zero_distance_forces_half

end GRHAttempt2Core
