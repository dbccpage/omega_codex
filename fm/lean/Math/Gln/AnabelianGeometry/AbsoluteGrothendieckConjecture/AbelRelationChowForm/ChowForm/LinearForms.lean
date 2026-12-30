import Mathlib.RingTheory.Nullstellensatz
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
open MvPolynomial
noncomputable section

def pointLinearForm {Ω : Type} [Field Ω] {n : ℕ} (y : Fin n → Ω) : MvPolynomial (Fin n) Ω :=
  ∑ j, C (y j) * X j

theorem eval_pointLinearForm {Ω : Type} [Field Ω] {n : ℕ} (y w : Fin n → Ω) :
    eval w (pointLinearForm y) = ∑ j, w j * y j := by
  simp [pointLinearForm, mul_comm]

theorem coeff_pointLinearForm {Ω : Type} [Field Ω] {n : ℕ} (y : Fin n → Ω) (a : Fin n) :
    coeff (Finsupp.single a 1) (pointLinearForm y) = y a := by
  simp [pointLinearForm, CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_C_mul, CompatibilityTheory.MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]

theorem totalDegree_lin {Ω : Type} [Field Ω] {n : ℕ} (y : Fin n → Ω) (hy : y ≠ 0) :
    (pointLinearForm y).totalDegree = 1 := by
  apply le_antisymm
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    exact (totalDegree_mul _ _).trans (by simp)
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hy
    have h : coeff (Finsupp.single a 1) (pointLinearForm y) ≠ 0 := by rw [coeff_pointLinearForm]; exact ha
    have := le_totalDegree (CompatibilityTheory.MvPolynomial.mem_support_iff.mpr h)
    simpa using this

theorem lin_irred {Ω : Type} [Field Ω] {n : ℕ} (y : Fin n → Ω) (hy : y ≠ 0) :
    Irreducible (pointLinearForm y) := by
  have hd := totalDegree_lin y hy
  have h0 : pointLinearForm y ≠ 0 := by intro h; rw [h] at hd; simp at hd
  refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · obtain ⟨c, hc, e⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    rw [e, totalDegree_C] at hd; exact absurd hd (by norm_num)
  · have hA : A ≠ 0 := by rintro rfl; simp at hAB; exact h0 hAB
    have hB : B ≠ 0 := by rintro rfl; simp at hAB; exact h0 hAB
    have := totalDegree_mul_of_isDomain hA hB
    rw [← hAB, hd] at this
    rcases Nat.eq_zero_or_pos A.totalDegree with h | h
    · left
      rw [totalDegree_eq_zero_iff_eq_C] at h
      rw [h]; exact (isUnit_iff_ne_zero.mpr (fun hc => hA (by rw [h, hc, C_0]))).map C
    · right
      have h' : B.totalDegree = 0 := by omega
      rw [totalDegree_eq_zero_iff_eq_C] at h'
      rw [h']; exact (isUnit_iff_ne_zero.mpr (fun hc => hB (by rw [h', hc, C_0]))).map C

theorem lin_prime {Ω : Type} [Field Ω] {n : ℕ} (y : Fin n → Ω) (hy : y ≠ 0) :
    Prime (pointLinearForm y) := (lin_irred y hy).prime

theorem pointLinearForm_dvd_of_vanishes {Ω : Type} [Field Ω] [IsAlgClosed Ω] {n : ℕ} (y : Fin n → Ω) (hy : y ≠ 0)
    (F : MvPolynomial (Fin n) Ω) (hF : ∀ w : Fin n → Ω, ∑ j, w j * y j = 0 → eval w F = 0) :
    pointLinearForm y ∣ F := by
  have hp := lin_prime y hy
  have hI : (Ideal.span {pointLinearForm y}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have : F ∈ vanishingIdeal Ω (zeroLocus Ω (Ideal.span {pointLinearForm y})) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    have := hx _ (Ideal.subset_span rfl)
    change eval x (pointLinearForm y) = 0 at this
    change eval x F = 0
    rw [eval_pointLinearForm] at this
    exact hF x this
  rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical, Ideal.mem_span_singleton] at this
  exact this

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
