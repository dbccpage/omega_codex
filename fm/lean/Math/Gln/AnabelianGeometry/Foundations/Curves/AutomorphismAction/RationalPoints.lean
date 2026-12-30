import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.CartierOperator

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem aut_mem_functions_of_rational {C : Cv K Ω} {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C)
    {L : IntermediateField K Ω} (hL : k0 K k Ω ≤ L) (f : C.F) (hf : f ∈ C.FunctionSubfieldOver L) :
    γ f ∈ C.FunctionSubfieldOver L := by
  have hle : C.FunctionSubfieldOver L ≤ (C.FunctionSubfieldOver L).comap γ.toRingEquiv.toRingHom := by
    refine Subfield.closure_le.2 ?_
    rintro x (hx | ⟨a, ha, rfl⟩)
    · have h0 : x ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl hx)
      have h1 := (hγ x).1 h0
      exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono hL)) h1
    · change γ (algebraMap Ω C.F a) ∈ C.FunctionSubfieldOver L
      rw [AlgEquiv.commutes]
      exact Subfield.subset_closure (Or.inr ⟨a, ha, rfl⟩)
  exact hle hf

theorem mem_FL_iff_apply_mem_FL {C : Cv K Ω} {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C)
    {L : IntermediateField K Ω} (hL : k0 K k Ω ≤ L) (f : C.F) :
    f ∈ C.FunctionSubfieldOver L ↔ γ f ∈ C.FunctionSubfieldOver L := by
  refine ⟨aut_mem_functions_of_rational hγ hL f, fun h => ?_⟩
  have := aut_mem_functions_of_rational (inv_mem_rationalAutomorphisms hγ) hL _ h
  simpa [AlgEquiv.aut_inv] using this

theorem rational_point_push_of_rational_aut {C : Cv K Ω} {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C)
    {L : IntermediateField K Ω} (hL : k0 K k Ω ≤ L) {V : C.CurvePlace₂} (hV : C.IsRationalPointOver L V) :
    C.IsRationalPointOver L (B.HPlace.push (ka γ) V) := by
  obtain ⟨⟨t, htL, ht⟩, h2⟩ := hV
  refine ⟨⟨γ t, aut_mem_functions_of_rational hγ hL t htL, isUnif_push_aut γ ht⟩, fun f hf hfV => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, γ g = f := ⟨γ⁻¹ f, by simp [AlgEquiv.aut_inv]⟩
  have hg : g ∈ C.FunctionSubfieldOver L := (mem_FL_iff_apply_mem_FL hγ hL g).2 hf
  have hgV : g ∈ V.1 := by
    have : (ka γ).σ.symm (γ g) ∈ V.1 := hfV
    simpa [ka] using this
  obtain ⟨a, ha, hlt⟩ := h2 g hg hgV
  refine ⟨a, ha, ?_⟩
  have e : γ g - algebraMap Ω C.F a = γ (g - algebraMap Ω C.F a) := by
    rw [map_sub, AlgEquiv.commutes]
  rw [e]
  have h1 : ¬ (B.HPlace.push (ka γ) V).1.valuation (γ 1) ≤
      (B.HPlace.push (ka γ) V).1.valuation (γ (g - algebraMap Ω C.F a)) := by
    rw [valuation_push_le_iff]; simpa using hlt
  simpa using h1

end PadicSections.G.Mv
