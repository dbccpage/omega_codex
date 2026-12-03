/-
Copyright (c) 2026 Anomalon / CODA living tree. All rights reserved.
Released under Apache 2.0 license.
AuthorityEffect: None.

Elementary arithmetic and predicate lemmas for the Riemann Hypothesis estate.
The names indicate intended applications, not formalized analytic objects.
A3-1 applies an assumed vanishing predicate at one point. All remaining
quantities are natural numbers: no Fourier transforms, matrices, eigenvalues,
integrals, quadrature errors, or real function spaces are defined here.
These declarations do not prove T = W_N, an operator norm estimate, a Simpson
remainder theorem, or the analytic bridge to RH.
-/

namespace Coda.RH.ElementaryTier

/-- Predicate saying that F vanishes beyond L in an arbitrary ordered domain.
    No compact support, logarithm, or prime sum is encoded. -/
def VanishesBeyond {α β : Type} [LT α] [Zero β] (F : α → β) (L : α) : Prop :=
  ∀ x, L < x → F x = 0

theorem a3_1_tail_vanishes {α β : Type} [LT α] [Zero β]
    (F : α → β) (L : α) (log_n : α)
    (h_supp : VanishesBeyond F L)
    (h_beyond : L < log_n) :
    F log_n = 0 :=
  h_supp log_n h_beyond

/-- Natural-number identity after both summands are assumed to equal a square.
    The hypotheses are not derived from convolution or Fourier evenness. -/
theorem a3_poles_identity (hatg_0 hatF_0 hatF_1 : Nat)
    (h_even : hatF_0 = hatg_0 * hatg_0)
    (h_symm : hatF_1 = hatg_0 * hatg_0) :
    hatF_0 + hatF_1 = 2 * (hatg_0 * hatg_0) := by
  omega

theorem a3_poles_nonneg (hatg_0 : Nat) :
    2 * (hatg_0 * hatg_0) >= 0 := by
  omega

/-- Natural-number distributivity identity for a proposed scaled row sum.
    Matrix-entry bounds and the comparison with an operator norm are external. -/
theorem tw_01_row_sum_algebra (k E_T : Nat) :
    2 * E_T + k * 3 * E_T = (3 * k + 2) * E_T := by
  have h1 : 2 * E_T + k * 3 * E_T = (2 + k * 3) * E_T := by
    rw [Nat.add_mul]
  have h2 : 2 + k * 3 = 3 * k + 2 := by omega
  rw [h1, h2]

theorem tw_01_c_star_d4 :
    3 * 4 - 1 = 11 := by
  decide

/-- A natural-number product is nonnegative. This does not bound the error of
    a quadrature rule or establish a fourth-derivative supremum. -/
theorem simp_01_nonneg (b a h M_4 : Nat) (_h_ba : b >= a) :
    (b - a) * (h * h * h * h) * M_4 >= 0 := by
  omega

/-- Product positivity for two positive natural numbers. The parameter names
    do not supply a vector norm, eigenvalue, or Rayleigh inequality. -/
theorem bdg_01_strict_positivity (lambda_min norm_c_sq : Nat)
    (h_lmin : lambda_min > 0)
    (h_norm : norm_c_sq > 0) :
    lambda_min * norm_c_sq > 0 :=
  Nat.mul_pos h_lmin h_norm

#print axioms a3_1_tail_vanishes
#print axioms a3_poles_identity
#print axioms a3_poles_nonneg
#print axioms tw_01_row_sum_algebra
#print axioms tw_01_c_star_d4
#print axioms simp_01_nonneg
#print axioms bdg_01_strict_positivity

end Coda.RH.ElementaryTier
