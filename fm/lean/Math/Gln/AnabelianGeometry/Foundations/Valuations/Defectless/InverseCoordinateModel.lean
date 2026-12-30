import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.ReductionIntegrality
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ}

theorem liesOverGaussPoint_inv_coordinate {t : F} {U : ValuationSubring F} (hG : LiesOverGaussPoint₂ b t U) : LiesOverGaussPoint₂ b t⁻¹ U := by
  refine ⟨hG.1, fun c hc => ?_⟩
  have ht1 : U.valuation t = 1 := by simpa using hG.2 0 b.O.zero_mem
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht1
  have hcU : algebraMap Ω F c ∈ U := (hG.1 c).2 hc
  have hsplit : t⁻¹ - algebraMap Ω F c = (1 - algebraMap Ω F c * t) * t⁻¹ := by
    field_simp
  rw [hsplit, map_mul, map_inv₀, ht1, inv_one, mul_one]
  rcases lt_or_eq_of_le ((U.valuation_le_one_iff _).2 hcU) with hlt | heq
  · rw [Valuation.map_sub_eq_of_lt_left _ (by rw [map_mul, ht1, mul_one, map_one]; exact hlt),
      map_one]
  · have hc0 : c ≠ 0 := by rintro rfl; simp at heq
    have hci : c⁻¹ ∈ b.O := by
      rw [← hG.1, ← U.valuation_le_one_iff, map_inv₀, map_inv₀, heq, inv_one]
    have : 1 - algebraMap Ω F c * t = -(algebraMap Ω F c * (t - algebraMap Ω F c⁻¹)) := by
      have hc0F : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).2 hc0
      rw [map_inv₀, mul_sub, mul_inv_cancel₀ hc0F]; ring
    rw [this, Valuation.map_neg, map_mul, heq, one_mul, hG.2 _ hci]

def InverseCoordinateModel (M : GaussModel b F) : GaussModel b F where
  t := M.t⁻¹
  n := M.n
  Fb := M.Fb
  fi := M.fi
  ag := M.ag
  V := M.V
  R := M.R
  ff := ⟨M.ff.1, fun h => M.ff.2.1 (IsAlgebraic.inv_iff.1 h), M.ff.2.2.1, fun U =>
    ⟨fun h => (M.ff.2.2.2 U).1 (by simpa using liesOverGaussPoint_inv_coordinate h),
     fun h => liesOverGaussPoint_inv_coordinate ((M.ff.2.2.2 U).2 h)⟩⟩
  rd := M.rd

theorem adjoin_inv_coordinate (M : GaussModel b F) : Ω⟮M.t⁻¹⟯ = Ω⟮M.t⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (mem_adjoin_simple_self Ω M.t)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have := inv_mem (mem_adjoin_simple_self Ω M.t⁻¹)
    rwa [inv_inv] at this

end
end PadicSections.G.LocalCurveModels
