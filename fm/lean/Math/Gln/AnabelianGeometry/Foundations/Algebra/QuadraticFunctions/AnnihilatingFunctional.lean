import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.NormalForm

namespace PadicSections.G.AnnihilatingFunctional

open PadicSections.G.ThirdDifferenceOperator PadicSections.G.ThetaVarieties MvPolynomial

variable {r : ℕ} {A : Type} [AddCommGroup A]

def Lν (ν : (Fin r → ℤ) →₀ ℤ) (g : (Fin r → ℤ) → A) : A := ∑ v ∈ ν.support, ν v • g v

theorem L_const (ν : (Fin r → ℤ) →₀ ℤ) (k : A) :
    Lν ν (fun _ => k) = (∑ v ∈ ν.support, ν v) • k := by
  simp [Lν, Finset.sum_smul]

theorem L_smul (ν : (Fin r → ℤ) →₀ ℤ) (m : (Fin r → ℤ) → ℤ) (k : A) :
    Lν ν (fun v => m v • k) = (∑ v ∈ ν.support, ν v * m v) • k := by
  simp [Lν, smul_smul, Finset.sum_smul]

theorem L_add (ν : (Fin r → ℤ) →₀ ℤ) (g h : (Fin r → ℤ) → A) :
    Lν ν (fun v => g v + h v) = Lν ν g + Lν ν h := by
  simp [Lν, smul_add, Finset.sum_add_distrib]

theorem L_sum {ι : Type} (ν : (Fin r → ℤ) →₀ ℤ) (s : Finset ι) (g : ι → (Fin r → ℤ) → A) :
    Lν ν (fun v => ∑ i ∈ s, g i v) = ∑ i ∈ s, Lν ν (g i) := by
  simp only [Lν, Finset.smul_sum]; exact Finset.sum_comm

section
variable {ν : (Fin r → ℤ) →₀ ℤ} (hν : K2 ν)
include hν

theorem k2_one : ∑ v ∈ ν.support, ν v = 0 := by
  have h := hν 1 (by simp)
  simpa [Finsupp.sum] using h

theorem k2_X (i : Fin r) : ∑ v ∈ ν.support, ν v * v i = 0 := by
  have h := hν (X i) (by rw [totalDegree_X]; norm_num)
  simpa [Finsupp.sum] using h

theorem sum_coeff_mul_coord_mul_coord_eq_zero (i j : Fin r) : ∑ v ∈ ν.support, ν v * (v i * v j) = 0 := by
  have h := hν (X i * X j) ((totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X]))
  simpa [Finsupp.sum] using h

theorem k2_cc (i : Fin r) : ∑ v ∈ ν.support, ν v * cc (v i) = 0 := by
  have h : 2 * ∑ v ∈ ν.support, ν v * cc (v i) =
      ∑ v ∈ ν.support, ν v * (v i * v i) - ∑ v ∈ ν.support, ν v * v i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_left_comm, two_mul_cc]; ring
  rw [sum_coeff_mul_coord_mul_coord_eq_zero hν, k2_X hν, sub_zero] at h
  omega

theorem functional_quadraticNormalForm_eq_zero (a0 : A) (b c : Fin r → A) (C : Fin r → Fin r → A) : Lν ν (QuadraticNormalForm a0 b c C) = 0 := by
  unfold QuadraticNormalForm
  simp only [L_add, L_sum, L_smul, L_const, k2_one hν, k2_X hν, sum_coeff_mul_coord_mul_coord_eq_zero hν, k2_cc hν, zero_smul,
    add_zero, Finset.sum_const_zero]

end

end PadicSections.G.AnnihilatingFunctional
