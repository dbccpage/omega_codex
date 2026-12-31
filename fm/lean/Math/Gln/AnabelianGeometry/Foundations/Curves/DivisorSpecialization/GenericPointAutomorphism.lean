import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.Reduction
import Gln.AnabelianGeometry.Foundations.FieldTheory.Transcendence.ExistsTranscendental

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem trdeg_constants_lt_aleph0 {p : ℕ} (hU : IsUniversalDomain p K k Ω) : Algebra.trdeg K (k0 K k Ω) < Cardinal.aleph0 := by
  have := TranscendentalOverConstants.k0_alg K k Ω hU.2.1.isAlgebraic
  rw [trdeg_eq_zero]
  exact Cardinal.aleph0_pos

theorem symm_mem_au {C : Cv K Ω} {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) : γ.symm ∈ RationalAutomorphisms k C :=
  by
  show ∀ f : C.F, _ ↔ _
  intro f
  have := hγ (γ.symm f)
  simp only [AlgEquiv.apply_symm_apply] at this
  exact this.symm

theorem mem_push_place_iff {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) (f : C.F) :
    f ∈ (B.HPlace.push (ka γ) V).1 ↔ γ.symm f ∈ V.1 := by
  show f ∈ V.1.comap _ ↔ _
  rw [ValuationSubring.mem_comap]
  rfl

theorem valuation_push_sub_lt_one_iff {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) (f : C.F) (a : Ω) :
    (B.HPlace.push (ka γ) V).1.valuation (f - algebraMap Ω C.F a) < 1 ↔
      V.1.valuation (γ.symm f - algebraMap Ω C.F a) < 1 := by
  have h2 : (ka γ).σ.symm (f - algebraMap Ω C.F a) = γ.symm f - algebraMap Ω C.F a := by
    show γ.symm (f - algebraMap Ω C.F a) = _
    rw [map_sub, AlgEquiv.commutes]
  have := B.HPlace.push_lt_iff (ka γ) V (f - algebraMap Ω C.F a) 1
  simp only [map_one, h2] at this
  exact this

theorem value_push_eq_value_symm {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) (f : C.F) :
    C.vl (B.HPlace.push (ka γ) V) f = C.vl V (γ.symm f) := by
  have ep : (fun a : Ω => (B.HPlace.push (ka γ) V).1.valuation (f - algebraMap Ω C.F a) < 1) =
      (fun a : Ω => V.1.valuation (γ.symm f - algebraMap Ω C.F a) < 1) :=
    funext fun a => propext (valuation_push_sub_lt_one_iff γ V f a)
  unfold Cv.vl
  simp only [ep]

theorem pointField_push_le {C : Cv K Ω} {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) (V : C.CurvePlace₂) :
    C.ptF (k0 K k Ω) (B.HPlace.push (ka γ) V) ≤ C.ptF (k0 K k Ω) V := by
  unfold Cv.ptF
  rw [IntermediateField.adjoin_le_iff]
  rintro a (ha | ⟨f, hf, hfV, rfl⟩)
  · exact IntermediateField.subset_adjoin _ _ (Or.inl ha)
  · apply IntermediateField.subset_adjoin
    refine Or.inr ⟨γ.symm f, ?_, (mem_push_place_iff γ V f).mp hfV, value_push_eq_value_symm γ V f⟩
    simpa using (hγ (γ.symm f)).mpr (by simpa using hf)

theorem push_symm_push₂ {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) :
    B.HPlace.push (ka γ.symm) (B.HPlace.push (ka γ) V) = V := by
  apply Subtype.ext
  ext x
  simp [B.HPlace.push, ka, ValuationSubring.mem_comap]

theorem ptF_eq {C : Cv K Ω} {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) (V : C.CurvePlace₂) :
    C.ptF (k0 K k Ω) (B.HPlace.push (ka γ) V) = C.ptF (k0 K k Ω) V := by
  refine le_antisymm (pointField_push_le hγ V) ?_
  have := pointField_push_le (symm_mem_au hγ) (B.HPlace.push (ka γ) V)
  rwa [push_symm_push₂] at this

theorem genericPoint_push_of_mem_au {C : Cv K Ω} {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) {V : C.CurvePlace₂}
    (hV : C.IsGenericPointOver (k0 K k Ω) V) : C.IsGenericPointOver (k0 K k Ω) (B.HPlace.push (ka γ) V) := by
  intro f hf hnot ⟨hmem, a, ha, hlt⟩
  have hf' : γ.symm f ∈ C.FunctionSubfieldOver (k0 K k Ω) := (symm_mem_au hγ f).mp hf
  refine hV (γ.symm f) hf' ?_ ⟨(mem_push_place_iff γ V f).mp hmem, a, ha, (valuation_push_sub_lt_one_iff γ V f a).mp hlt⟩
  rintro ⟨b, hb, hbe⟩
  apply hnot
  refine ⟨b, hb, ?_⟩
  have := congrArg γ hbe
  simpa [AlgEquiv.commutes] using this

end

end PadicSections.G.Mv
