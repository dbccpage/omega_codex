import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FontaineTheta.CyclotomicCharacter
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.Lifting
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

theorem P2_holds : P2 := by
  intro l _ B _ O sh k ϖ q R _ D te θ X u hB hF
  obtain ⟨⟨t, ht⟩, -⟩ := HilbertFormsHodgeTate.B4s_of l B O sh k ϖ q R D te θ hB
  have hϖ : ϖ ≠ 0 := D.uf.1.1
  set X₀ : R := D.al ϖ⁻¹ * (D.al ϖ - te t) with hX₀
  have hX₀e : D.al ϖ * X₀ = D.al ϖ - te t := by
    rw [hX₀, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hϖ, map_one, one_mul]
  have H2 := HilbertFormsHodgeTate.B2_of HilbertFormsHodgeTate.twoGeneratorIdeal_holds l B O sh k ϖ q R D te θ t X₀ hB ht hX₀e
  have hθX : θ X = 0 := (hF.th.2.2 X).2.2.2.mpr (dvd_refl X)
  have hθX₀ : θ X₀ = 0 := ((H2.1 X₀).2.1).mpr (dvd_refl _)
  obtain ⟨m, hm⟩ := ((H2.1 X).2.1).mp hθX
  obtain ⟨v, hv⟩ := (hF.th.2.2 X₀).2.2.2.mp hθX₀
  have hvm : v * m = 1 := by
    have h : X * (v * m - 1) = 0 := by
      have e : X * (v * m) = X := by rw [← mul_assoc, ← hv, ← hm]
      rw [mul_sub, e, mul_one, sub_self]
    have := (hF.th.2.2 (v * m - 1)).2.2.1
    rw [h, norm_zero] at this
    exact sub_eq_zero.mp (norm_eq_zero.mp this.symm)
  have hθvm : θ v * θ m = 1 := by rw [← map_mul, hvm, map_one]
  have hθv : θ v ≠ 0 := left_ne_zero_of_mul_eq_one hθvm
  let u₀ : Au l → R := fun σ => u σ * D.ac σ v * m
  have hu₀ : ∀ σ, IsIsometryFixingField k σ → D.ac σ X₀ = u₀ σ * X₀ := by
    intro σ hσ
    rw [hv, map_mul, (hF.ga σ hσ).1]
    simp only [u₀]
    linear_combination (-(u σ * D.ac σ v * X)) * hvm
  obtain ⟨b₀, hb₀, hb₀'⟩ := LtL_P2_M.exists_theta_mul_eq_chi_mul l B O sh k ϖ q R D te θ t X₀ u₀ hB ht hX₀e hu₀
  refine ⟨θ v * b₀, mul_ne_zero hθv hb₀, fun σ hσ => ?_⟩
  have e := hb₀' σ hσ
  simp only [u₀, map_mul, ((hF.ga σ hσ).2 v).1] at e
  rw [map_mul]
  linear_combination (θ v) * e + (-(θ (u σ) * σ (θ v) * σ b₀)) * hθvm
end PadicSections.G.LocalCurveModels
