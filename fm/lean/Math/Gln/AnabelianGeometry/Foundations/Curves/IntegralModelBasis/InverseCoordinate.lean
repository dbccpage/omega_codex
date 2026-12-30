import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem liesOverGaussPoint_inv₂ {t : F} {U : ValuationSubring F} (h : LiesOverGaussPoint₂ b t U) : LiesOverGaussPoint₂ b t⁻¹ U := by
  refine ⟨h.1, fun c hc => ?_⟩
  have ht : U.valuation t = 1 := by simpa using h.2 0 b.O.zero_mem
  have hti : U.valuation t⁻¹ = 1 := by rw [map_inv₀, ht, inv_one]
  by_cases hc00 : c = 0
  · subst hc00; simpa using hti
  by_cases hci : c⁻¹ ∈ b.O
  · have hc0 : c ≠ 0 := hc00
    have hcv : U.valuation (algebraMap Ω F c) = 1 := by
      have h1 : algebraMap Ω F c ∈ U := (h.1 c).2 hc
      have h2 : algebraMap Ω F c⁻¹ ∈ U := (h.1 _).2 hci
      have h3 : U.valuation (algebraMap Ω F c) * U.valuation (algebraMap Ω F c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one, map_one]
      have a1 := (U.valuation_le_one_iff _).2 h1
      have a2 := (U.valuation_le_one_iff _).2 h2
      by_contra hne
      have hlt : U.valuation (algebraMap Ω F c) < 1 := lt_of_le_of_ne a1 hne
      have : U.valuation (algebraMap Ω F c) * U.valuation (algebraMap Ω F c⁻¹) < 1 :=
        lt_of_lt_of_le (mul_lt_one_of_lt_of_le hlt a2) le_rfl
      rw [h3] at this; exact lt_irrefl _ this
    have hc0' : algebraMap Ω F c ≠ 0 := by simpa using hc0
    have ht0 : t ≠ 0 := by intro h0; rw [h0, map_zero] at ht; exact zero_ne_one ht
    have key : t⁻¹ - algebraMap Ω F c = -(algebraMap Ω F c * t⁻¹) * (t - algebraMap Ω F c⁻¹) := by
      rw [map_inv₀]; field_simp; ring
    rw [key, map_mul, Valuation.map_neg, map_mul, hcv, hti, h.2 _ hci]; simp
  · have hlt : U.valuation (algebraMap Ω F c) < 1 := by
      by_cases hc0 : c = 0
      · simp [hc0]
      have h1 : algebraMap Ω F c ∈ U := (h.1 c).2 hc
      have h2 : algebraMap Ω F c⁻¹ ∉ U := fun hh => hci ((h.1 _).1 hh)
      have a1 := (U.valuation_le_one_iff _).2 h1
      refine lt_of_le_of_ne a1 fun heq => h2 ?_
      rw [← U.valuation_le_one_iff, map_inv₀, map_inv₀, heq, inv_one]
    have : U.valuation (t⁻¹ + -algebraMap Ω F c) = U.valuation t⁻¹ :=
      Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, hti]; exact hlt)
    rw [sub_eq_add_neg, this, hti]

theorem liesOverGaussPoint_inv_iff {t : F} {U : ValuationSubring F} : LiesOverGaussPoint₂ b t⁻¹ U ↔ LiesOverGaussPoint₂ b t U :=
  ⟨fun h => by simpa using liesOverGaussPoint_inv₂ h, liesOverGaussPoint_inv₂⟩

def InverseGaussModel (M : GaussModel b F) : GaussModel b F :=
  { M with t := M.t⁻¹
           ff := ⟨M.ff.1, fun h => M.ff.2.1 (by simpa using h.inv), M.ff.2.2.1,
             fun U => liesOverGaussPoint_inv_iff.trans (M.ff.2.2.2 U)⟩ }

theorem inverseGaussModel_t (M : GaussModel b F) : (InverseGaussModel M).t = M.t⁻¹ := rfl

end
end PadicSections.G.LocalCurveModels
