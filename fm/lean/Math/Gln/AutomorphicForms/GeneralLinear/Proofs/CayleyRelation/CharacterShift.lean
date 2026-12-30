import Gln.AutomorphicForms.GeneralLinear.Proofs.CayleyRelation.CharacterShiftLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyCharacterShift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators GeneralLinearForms.CayleyRelation

theorem fin (E X P q U V : ℂ) (K : U * V = 1 / q) : E * X / (P * q) = E / P * (U * (X * V)) := by
  rw [show U * (X * V) = X * (U * V) by ring, K]
  ring

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → DeterminantOperators.DetArchimedeanInclusion → DeterminantOperators.ArchimedeanPlaceCoordinates → DeterminantOperators.EmbeddingRingMapSection → St_chr := by
  intro _ hln _ hue hS k _ _ n σ
  refine ⟨fun e w t => ?_, fun e he hσ w t => ?_⟩
  · have hr := isR _ e
    have d1 : dd ℝ = 1 := Module.finrank_self ℝ
    refine ⟨(-(t σ : ℤ) - 1, w - t σ - ((n : ℂ) - 1) / 2 - 1), ?_, fun y h => ?_⟩
    · simp only [rA, d1]; push_cast; ring
    have hx : ((-(t σ : ℤ) - 1, w - t σ - ((n : ℂ) - 1) / 2 - 1) : CharacterEntry) + e1 ℝ =
        (((0 : ℕ) : ℤ) - t σ, w - t σ - ((n : ℂ) - 1) / 2) := by
      unfold e1; rw [d1]; ext <;> simp
    obtain ⟨h1, h2⟩ := split (hln k) _ e y h _ ((hue k σ).1 e _)
    have hv : (dt h).val = h.val.det := rfl
    have hd0 : h.val.det ≠ 0 := hv ▸ (dt h).ne_zero
    have hcc : cc (dt h).val = ((h.val.det : ℝ) : ℂ) := by rw [hv]; simp [cc]
    have hd : (1 + ((h.val.det - 1 : ℝ) : ℂ).re) = h.val.det := by simp
    have hmd : md (dt h).val = |h.val.det| := by rw [hv]; simp [md, d1]
    refine ⟨?_, chE (by rw [d1]; exact one_ne_zero) (dt h) (by rw [hcc, hv]; simp) _, ?_⟩
    · rw [h1, (hS k σ).2.1, sS_one_add_uS hS, if_pos hr, hd, hcc]
    · rw [h1, h2, embeddingProduct_mul hS, sP_one_add_uS_of_isReal hS σ hr, norm_one_add_placeInclusion, if_pos hr, hd, hx, character_mul_modulus_rpow_eq, hmd, hcc, ofReal_add, mul_add, exp_add]
      apply fin
      have K := core (h.val.det : ℂ) |h.val.det| (abs_pos.2 hd0) (by simp) (t σ) 0
      rw [hv, Real.norm_eq_abs]
      simpa using K
  · have hr := not_isReal_of_completion_equiv_complex _ e
    have d2 : dd ℂ = 2 := Complex.finrank_real_complex
    set a := t σ with ha
    set b := t (ComplexEmbedding.conjugate σ) with hb
    refine ⟨((b : ℤ) - a - 1, w - ((a : ℂ) + b) / 2 - ((n : ℂ) - 1) / 2 - 1 / 2), ?_, fun y h => ?_⟩
    · simp only [rA, d2]; push_cast; ring
    have hx : (((b : ℤ) - a - 1, w - ((a : ℂ) + b) / 2 - ((n : ℂ) - 1) / 2 - 1 / 2) : CharacterEntry) + e1 ℂ =
        ((b : ℤ) - a, w - ((a : ℂ) + b) / 2 - ((n : ℂ) - 1) / 2) := by
      unfold e1; rw [d2]; ext <;> simp
    obtain ⟨h1, h2⟩ := split (hln k) _ e y h _ ((hue k σ).2 e he hσ _)
    have hv : (dt h).val = h.val.det := rfl
    have hd0 : h.val.det ≠ 0 := hv ▸ (dt h).ne_zero
    have hcc : cc (dt h).val = h.val.det := by rw [hv]; simp [cc]
    have hd : 1 + (h.val.det - 1) = h.val.det := by ring
    have hmd : md (dt h).val = ‖h.val.det‖ ^ 2 := by rw [hv]; simp [md, d2]
    refine ⟨?_, chE (by rw [d2]; exact two_ne_zero) (dt h) (by rw [hcc, hv]) _, ?_⟩
    · rw [h1, (hS k σ).2.1, sS_one_add_uS hS, if_neg hr, hd, hcc]
    · rw [h1, h2, embeddingProduct_mul hS, sP_one_add_uS_of_not_isReal hS σ hr, norm_one_add_placeInclusion, if_neg hr, hd, hx, character_mul_modulus_rpow_eq, hmd, hcc, ofReal_add, mul_add, exp_add]
      apply fin
      have K := core h.val.det ‖h.val.det‖ (norm_pos_iff.2 hd0) rfl a b
      rw [hv, ← K, Real.log_pow]
      congr 3
      push_cast
      ring

end GeneralLinearForms.Proofs₂.CayleyCharacterShift
