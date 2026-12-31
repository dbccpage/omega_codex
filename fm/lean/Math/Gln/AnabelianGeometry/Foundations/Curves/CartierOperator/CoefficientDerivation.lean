import Mathlib

noncomputable section

open Polynomial

namespace PadicSections.G.Mv

variable {R : Type} [Field R] (D : Derivation ℤ R R)

def CoeffDerivation₂ : Derivation ℤ R[X] R[X] := by
  letI : Differential R := ⟨D⟩
  exact Differential.mapCoeffs

theorem coeff_coeffDerivation₂ (f : R[X]) (n : ℕ) : (CoeffDerivation₂ D f).coeff n = D (f.coeff n) := rfl

theorem coeffDerivation₂_C (a : R) : CoeffDerivation₂ D (C a) = C (D a) := by
  ext n
  rw [coeff_coeffDerivation₂, coeff_C, coeff_C]
  split_ifs <;> simp

theorem coeffDerivation₂_natCast (k : ℕ) : CoeffDerivation₂ D (k : R[X]) = 0 := by
  ext n
  rw [coeff_coeffDerivation₂, ← C_eq_natCast, coeff_C]
  split_ifs <;> simp

theorem coeffDerivation₂_X : CoeffDerivation₂ D (X : R[X]) = 0 := by
  ext n
  rw [coeff_coeffDerivation₂, coeff_X]
  split_ifs <;> simp

theorem derivative_coeffDerivation (f : R[X]) :
    derivative (CoeffDerivation₂ D f) = CoeffDerivation₂ D (derivative f) := by
  ext n
  rw [coeff_derivative, coeff_coeffDerivation₂, coeff_coeffDerivation₂, coeff_derivative]
  have h1 : ((n : R) + 1) = ((n + 1 : ℕ) : R) := by push_cast; ring
  rw [h1, Derivation.leibniz, Derivation.map_natCast]
  simp [smul_eq_mul, mul_comm]

variable (u : R)

def TwistedIteratePoly : ℕ → R[X]
  | 0 => 1
  | n + 1 => CoeffDerivation₂ D (TwistedIteratePoly n) + C u * X * TwistedIteratePoly n

theorem twistedIteratePoly_succ (n : ℕ) : TwistedIteratePoly D u (n + 1) =
    CoeffDerivation₂ D (TwistedIteratePoly D u n) + C u * X * TwistedIteratePoly D u n := rfl

theorem twistedIteratePoly_sub {n m : ℕ} (hm : m < n) : TwistedIteratePoly D u (n - m) =
    CoeffDerivation₂ D (TwistedIteratePoly D u (n - (m + 1))) + C u * X * TwistedIteratePoly D u (n - (m + 1)) := by
  obtain ⟨j, hj⟩ : ∃ j, n - m = j + 1 ∧ n - (m + 1) = j := ⟨n - (m + 1), by omega, rfl⟩
  rw [hj.1, hj.2]; rfl

theorem coeffDerivation_C_mul₂ (a : R) (g : R[X]) :
    CoeffDerivation₂ D (C a * g) = C (D a) * g + C a * CoeffDerivation₂ D g := by
  rw [Derivation.leibniz, coeffDerivation₂_C, smul_eq_mul, smul_eq_mul]; ring

theorem derivative_Y (n : ℕ) : derivative (TwistedIteratePoly D u n) =
    ∑ m ∈ Finset.range n, ((n.choose (m + 1) : ℕ) : R[X]) *
      (C ((⇑D)^[m] u) * TwistedIteratePoly D u (n - (m + 1))) := by
  induction n with
  | zero => simp [TwistedIteratePoly]
  | succ n ih =>
    rw [twistedIteratePoly_succ, derivative_add, derivative_coeffDerivation, ih, derivative_mul,
      derivative_mul, derivative_C, derivative_X, ih, map_sum]
    have e1 : ∀ m ∈ Finset.range n, CoeffDerivation₂ D (((n.choose (m + 1) : ℕ) : R[X]) *
        (C ((⇑D)^[m] u) * TwistedIteratePoly D u (n - (m + 1)))) =
        ((n.choose (m + 1) : ℕ) : R[X]) * (C ((⇑D)^[m + 1] u) * TwistedIteratePoly D u (n - (m + 1)) +
          C ((⇑D)^[m] u) * CoeffDerivation₂ D (TwistedIteratePoly D u (n - (m + 1)))) := by
      intro m _
      rw [Derivation.leibniz, coeffDerivation₂_natCast, smul_zero, add_zero, smul_eq_mul,
        coeffDerivation_C_mul₂, Function.iterate_succ_apply']
    rw [Finset.sum_congr rfl e1]
    have e2 : ∀ m ∈ Finset.range (n + 1), (((n + 1).choose (m + 1) : ℕ) : R[X]) *
        (C ((⇑D)^[m] u) * TwistedIteratePoly D u (n + 1 - (m + 1))) =
        ((n.choose m : ℕ) : R[X]) * (C ((⇑D)^[m] u) * TwistedIteratePoly D u (n - m)) +
        ((n.choose (m + 1) : ℕ) : R[X]) * (C ((⇑D)^[m] u) * TwistedIteratePoly D u (n - m)) := by
      intro m _
      rw [Nat.choose_succ_succ, Nat.cast_add, show n + 1 - (m + 1) = n - m by omega]; ring
    rw [Finset.sum_congr rfl e2, Finset.sum_add_distrib, Finset.sum_range_succ',
      Finset.sum_range_succ (fun m => ((n.choose (m + 1) : ℕ) : R[X]) * _)]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right,
      Nat.cast_one, one_mul, Function.iterate_zero, id_eq, Nat.sub_zero]
    have e3 : ∀ m ∈ Finset.range n, ((n.choose (m + 1) : ℕ) : R[X]) *
        (C ((⇑D)^[m] u) * TwistedIteratePoly D u (n - m)) =
        ((n.choose (m + 1) : ℕ) : R[X]) * (C ((⇑D)^[m] u) * CoeffDerivation₂ D (TwistedIteratePoly D u (n - (m + 1)))) +
        C u * X * (((n.choose (m + 1) : ℕ) : R[X]) * (C ((⇑D)^[m] u) * TwistedIteratePoly D u (n - (m + 1)))) := by
      intro m hm
      rw [twistedIteratePoly_sub D u (Finset.mem_range.1 hm)]; ring
    rw [Finset.sum_congr rfl e3, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [mul_add, Finset.sum_add_distrib]
    ring

end PadicSections.G.Mv
