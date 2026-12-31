import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.PrimeSpecialization.PolynomialReduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k K₁ : Type} [Field k] [Field K₁] [Algebra k K₁]

theorem inv_mul_le_one_of_le_of_ne_zero {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a b : Γ) (ha : a ≠ 0)
    (h : b ≤ a) : a⁻¹ * b ≤ 1 :=
  calc a⁻¹ * b ≤ a⁻¹ * a := by gcongr
    _ = 1 := inv_mul_cancel₀ ha

theorem inv_mul_lt_one_of_one_lt_of_le_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a b : Γ) (ha : 1 < a)
    (h : b ≤ 1) : a⁻¹ * b < 1 :=
  calc a⁻¹ * b ≤ a⁻¹ * 1 := by gcongr
    _ = a⁻¹ := mul_one _
    _ < 1 := inv_lt_one_of_one_lt₀ ha

theorem gauss_lemma_coeff_valuation_le_one {σ : Type} [IsAlgClosed k] (hF : IsFunField k K₁) (P : HPlace k K₁)
    {f q : MvPolynomial σ K₁} {fb : MvPolynomial σ k} (hf : E2RedAt P f fb) (hfb : fb ≠ 0)
    (hfq : ∀ d, P.1.valuation ((f * q).coeff d) ≤ 1) :
    ∀ d, P.1.valuation (q.coeff d) ≤ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨d0, hd0⟩ := hcon
  have hd0s : d0 ∈ q.support := by
    rw [CompatibilityTheory.MvPolynomial.mem_support_iff]
    intro h0
    rw [h0, map_zero] at hd0
    exact not_lt.2 zero_le (lt_trans zero_lt_one hd0)
  obtain ⟨ds, hds, hmax⟩ := Finset.exists_max_image q.support (fun d => P.1.valuation (q.coeff d))
    ⟨d0, hd0s⟩
  set μ := q.coeff ds with hμ
  have hμ1 : 1 < P.1.valuation μ := lt_of_lt_of_le hd0 (hmax d0 hd0s)
  have hμ0 : μ ≠ 0 := CompatibilityTheory.MvPolynomial.mem_support_iff.1 hds
  have hvμ0 : P.1.valuation μ ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact hμ0
  set q' := MvPolynomial.C μ⁻¹ * q with hq'
  have hq'r : ∀ d, P.1.valuation (q'.coeff d) ≤ 1 := by
    intro d
    rw [hq', CompatibilityTheory.MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    by_cases hd : d ∈ q.support
    · exact inv_mul_le_one_of_le_of_ne_zero _ _ hvμ0 (hmax d hd)
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hd, map_zero, mul_zero]; exact zero_le
  obtain ⟨qb, hqb⟩ := exists_polynomial_reduction_of_valuation_le_one hF P hq'r
  have hq'1 : q'.coeff ds = 1 := by
    rw [hq', CompatibilityTheory.MvPolynomial.coeff_C_mul, ← hμ, inv_mul_cancel₀ hμ0]
  have hqb0 : qb ≠ 0 := by
    intro h0
    have := reduction_coeff_eq_one hqb hq'1
    rw [h0, CompatibilityTheory.MvPolynomial.coeff_zero] at this
    exact zero_ne_one this
  have hsmall : E2RedAt P (f * q') 0 := by
    apply polynomial_reduction_zero_of_valuation_lt_one
    intro d
    rw [hq', mul_left_comm, CompatibilityTheory.MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    exact inv_mul_lt_one_of_one_lt_of_le_one _ _ hμ1 (hfq d)
  have := polynomial_reduction_unique (polynomial_reduction_mul hf hqb) hsmall
  exact mul_ne_zero hfb hqb0 this

end G
end PadicSections

end
