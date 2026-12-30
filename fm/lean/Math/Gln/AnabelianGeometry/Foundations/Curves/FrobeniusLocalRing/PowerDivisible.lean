import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.LocalRingMain

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem pow_mul_inv_mem_spanRegularFunctionsOver (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (p : ℕ)
    (L : IntermediateField K Ω) (V : C.CurvePlace₂) {w τ : C.F} {m c : ℕ} (hwL : w ∈ C.FunctionSubfieldOver L)
    (hτ : B.IsUnif V τ) (hw : V.1.valuation w = V.1.valuation τ ^ m) (hm : m ≤ p ^ c)
    {e : C.F} (heL : e ∈ C.FunctionSubfieldOver L) (heV : e ∈ V.1) (he0 : C.vl V e = 0) :
    e ^ (p ^ c) * w⁻¹ ∈ C.SpanRegularFunctionsOver L V ∧ e ^ (p ^ c) = w * (e ^ (p ^ c) * w⁻¹) := by
  have hτ0 : τ ≠ 0 := PadicSections.G.UniformizerValuationBounds.unif_ne V hτ
  have hvτ : V.1.valuation τ ≠ 0 := by simpa using hτ0
  have hvw : V.1.valuation w ≠ 0 := by rw [hw]; exact pow_ne_zero _ hvτ
  have hw0 : w ≠ 0 := by rintro rfl; exact hvw (by simp)
  have hlt : V.1.valuation e < 1 := by
    have := C.valuation_sub_placeValue_lt_one_of_mem hF hΩ V heV
    rwa [he0, map_zero, sub_zero] at this
  have hle : V.1.valuation e ≤ V.1.valuation τ := hτ.2 e hlt
  have hτ1 : V.1.valuation τ ≤ 1 := hτ.1.le
  have hle2 : V.1.valuation (e ^ (p ^ c)) ≤ V.1.valuation w := by
    rw [map_pow, hw]
    calc V.1.valuation e ^ (p ^ c) ≤ V.1.valuation τ ^ (p ^ c) := pow_le_pow_left₀ zero_le' hle _
      _ ≤ V.1.valuation τ ^ m := pow_le_pow_right_of_le_one' hτ1 hm
  have hmem : e ^ (p ^ c) * w⁻¹ ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_mul, map_inv₀]
    calc V.1.valuation (e ^ (p ^ c)) * (V.1.valuation w)⁻¹ ≤
          V.1.valuation w * (V.1.valuation w)⁻¹ := mul_le_mul_left hle2 _
      _ = 1 := mul_inv_cancel₀ hvw
  refine ⟨C.mem_spanRegularFunctionsOver L V (mul_mem (pow_mem heL _) (inv_mem hwL)) hmem, ?_⟩
  field_simp

end PadicSections.G.Mv
