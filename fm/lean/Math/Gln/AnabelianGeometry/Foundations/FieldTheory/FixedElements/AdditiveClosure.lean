import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part11

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem specializesTo_add {s : Sp Ω} {a b a' b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a' b') : s.SpecializesTo₂ (a + a') (b + b') := by
  obtain ⟨ha, hb⟩ := h
  obtain ⟨ha', hb'⟩ := h'
  refine ⟨add_mem ha ha', ?_⟩
  have : (⟨a + a', add_mem ha ha'⟩ : s.w) = ⟨a, ha⟩ + ⟨a', ha'⟩ := rfl
  rw [this, map_add, hb, hb']

theorem specializesTo_mul₂ {s : Sp Ω} {a b a' b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a' b') : s.SpecializesTo₂ (a * a') (b * b') := by
  obtain ⟨ha, hb⟩ := h
  obtain ⟨ha', hb'⟩ := h'
  refine ⟨mul_mem ha ha', ?_⟩
  have : (⟨a * a', mul_mem ha ha'⟩ : s.w) = ⟨a, ha⟩ * ⟨a', ha'⟩ := rfl
  rw [this, map_mul, hb, hb']

variable (T : ThetaVarietyData K Ω)

theorem rg_add_fun {L : IntermediateField K Ω} {d g g' : T.M → Ω} (h : T.IsRationalPeriodicFunction L d g) (h' : T.IsRationalPeriodicFunction L d g') :
    T.IsRationalPeriodicFunction L d (fun X => g X + g' X) := by
  refine ⟨fun X hX => ?_, fun s X hs hX => specializesTo_add (h.2 s X hs hX) (h'.2 s X hs hX)⟩
  obtain ⟨a1, a2, a3⟩ := h.1 X hX
  obtain ⟨b1, b2, b3⟩ := h'.1 X hX
  refine ⟨IntermediateField.add_mem _ a1 b1, fun y hy => by dsimp only; rw [a2 y hy, b2 y hy], fun σ hσ => ?_⟩
  dsimp only
  rw [a3 σ hσ, b3 σ hσ, map_add]

theorem rg_const_mul {L : IntermediateField K Ω} {d g : T.M → Ω} (c : Ω) (hc : c ∈ L) (h : T.IsRationalPeriodicFunction L d g) :
    T.IsRationalPeriodicFunction L d (fun X => c * g X) := by
  refine ⟨fun X hX => ?_, fun s X hs hX => specializesTo_mul₂ (hs c hc) (h.2 s X hs hX)⟩
  obtain ⟨a1, a2, a3⟩ := h.1 X hX
  refine ⟨IntermediateField.mul_mem _ ((le_sup_left : L ≤ L ⊔ T.fl X) hc) a1,
    fun y hy => by dsimp only; rw [a2 y hy], fun σ hσ => ?_⟩
  dsimp only
  rw [a3 σ hσ, map_mul, hσ c hc]

theorem add_mem_sections {L : IntermediateField K Ω} {n : ℕ} {A : T.M} {f f' : T.M → Ω}
    (hf : f ∈ T.Sec L n A) (hf' : f' ∈ T.Sec L n A) : (fun X => f X + f' X) ∈ T.Sec L n A := by
  intro B hB hs
  have := rg_add_fun T (hf B hB hs) (hf' B hB hs)
  simpa only [add_div] using this

theorem const_mul_mem_sec {L : IntermediateField K Ω} {n : ℕ} {A : T.M} {f : T.M → Ω} (c : Ω) (hc : c ∈ L)
    (hf : f ∈ T.Sec L n A) : (fun X => c * f X) ∈ T.Sec L n A := by
  intro B hB hs
  have := rg_const_mul T c hc (hf B hB hs)
  simpa only [mul_div_assoc] using this

theorem fx_add_of_fx₃ {L : IntermediateField K Ω} {A B : T.M} (hA : T.IsFixedOverSubfield L A) (hB : T.IsFixedOverSubfield L B) :
    T.IsFixedOverSubfield L (A + B) := fun σ hσ => by rw [smul_add, hA σ hσ, hB σ hσ]

theorem fx_neg_of_fx₂ {L : IntermediateField K Ω} {A : T.M} (hA : T.IsFixedOverSubfield L A) :
    T.IsFixedOverSubfield L (-A) := fun σ hσ => by rw [smul_neg, hA σ hσ]

theorem fx_zero_point {L : IntermediateField K Ω} : T.IsFixedOverSubfield L 0 := fun σ _ => smul_zero σ

end PadicSections.G.Mv
