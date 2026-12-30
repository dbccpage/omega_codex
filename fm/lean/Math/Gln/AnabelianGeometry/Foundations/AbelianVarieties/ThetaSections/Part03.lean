import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.DenominatorRatio
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.ZerosUnderReduction

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem div_eq_div_mul_div_of_ne_zero {Ω : Type} [Field Ω] {a u w : Ω} (hu : u ≠ 0) : a / w = a / u * (u / w) := by
  by_cases hw : w = 0
  · simp [hw]
  · field_simp

theorem s0b_of : ThetaFunctionFirstStatement → S0b := by
  intro hN p K k Ω _ _ _ _ _ _ _ hp hU h T hT L hL n A f hn hA hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hf0 X hX hfX
    apply hf0
    funext Y
    obtain ⟨-, hY⟩ := hT.o6d L hL X hX
    obtain ⟨s, hs, hd, -⟩ := hY Y
    have h1 := section_reduction_eq_zero hp hU T hT L hL hn hA hf s X hs hfX
    have e : Y = T.red s X + -(T.red s X - Y) := by abel
    rw [e, section_quasi_periodic hp hU T hT L hL hn hA hf _ _ (T.Λ.neg_mem hd), h1, mul_zero]
    rfl
  · intro L' hL' hLL
    rw [ThetaVarietyData.Sec, Set.mem_ofPred_eq] at hf ⊢
    intro B' hB' hs'
    apply ThetaVarietyData.isRationalPeriodicFunction_of_locally
    intro F
    obtain ⟨B, hB, hsB, hFB⟩ := exists_decomposition_denominator_ne_zero hp hU T hT L hL n hn A F hA
    have hR := regular_denominator_ratio hN hp hU T hT L' hL' hn B B'
      (fun i => ThetaVarietyData.fixed_mono_intermediateField T hLL (hB i)) hB' (by rw [hsB, hs'])
    have R := ThetaVarietyData.isRationalPeriodicFunction_mul T (ThetaVarietyData.isRationalPeriodicFunction_mono T hLL (hf B hB hsB)) hR
    refine ⟨_, _, R, fun X hX => ⟨div_eq_div_mul_div_of_ne_zero (hFB X hX), fun hd => mul_ne_zero (hFB X hX) hd⟩⟩
  · intro s X hs h0
    exact section_reduction_eq_zero hp hU T hT L hL hn hA hf s X hs h0
  · intro f' hf'
    rw [ThetaVarietyData.Sec, Set.mem_ofPred_eq] at hf hf'
    apply ThetaVarietyData.isRationalPeriodicFunction_of_locally
    intro F
    obtain ⟨B, hB, hsB, hFB⟩ := exists_decomposition_denominator_ne_zero hp hU T hT L hL n hn A F hA
    have R := ThetaVarietyData.isRationalPeriodicFunction_div T (hf B hB hsB) (hf' B hB hsB)
    refine ⟨_, _, R, fun X hX => ⟨?_, ?_⟩⟩
    · simp only [Pi.div_apply]
      rw [div_div_div_cancel_right₀ (hFB X hX)]
    · intro hd
      exact mul_ne_zero (mul_ne_zero (hFB X hX) (hFB X hX)) (div_ne_zero hd (hFB X hX))

end PadicSections.G.ThetaVarieties
