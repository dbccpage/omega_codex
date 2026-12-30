import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceEquivariance.SourceAutomorphisms
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear

open Classical

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem mem_place_of_generic {C : Cv K Ω} {P : C.CurvePlace₂} (hP : C.IsGenericPointOver (k0 K k Ω) P) {g : C.F}
    (hg : g ∈ C.FunctionSubfieldOver (k0 K k Ω)) : g ∈ P.1 := by
  by_contra hgP
  have hinv : g⁻¹ ∈ P.1 := (P.1.mem_or_inv_mem g).resolve_left hgP
  have hv1 : P.1.valuation g⁻¹ ≤ 1 := (P.1.valuation_le_one_iff _).2 hinv
  have hvne : P.1.valuation g⁻¹ ≠ 1 := by
    intro h1
    rw [map_inv₀, inv_eq_one] at h1
    exact hgP ((P.1.valuation_le_one_iff _).1 h1.le)
  refine hP g⁻¹ (Subfield.inv_mem _ hg) ?_ ⟨hinv, 0, IntermediateField.zero_mem _, ?_⟩
  · rintro ⟨a, -, ha⟩
    apply hgP
    rw [← inv_inv g, ← ha, ← map_inv₀]
    exact P.2.1 _
  · rw [map_zero, sub_zero]
    exact lt_of_le_of_ne hv1 hvne

theorem value_ne_zero_of_generic {C : Cv K Ω} (hC : C.IsCurveModel) [IsAlgClosed Ω] {P : C.CurvePlace₂}
    (hP : C.IsGenericPointOver (k0 K k Ω) P) {g : C.F} (hg : g ∈ C.FunctionSubfieldOver (k0 K k Ω)) (hg0 : g ≠ 0) :
    C.vl P g ≠ 0 := by
  intro h0
  have hs := PlaceValueLinearity.valuation_sub_value_lt_one₄ C hC.1 P g (mem_place_of_generic hP hg)
  rw [h0] at hs
  by_cases hc : g ∈ algebraMap Ω C.F '' (k0 K k Ω : Set Ω)
  · obtain ⟨a, -, rfl⟩ := hc
    rw [PlaceValueLinearity.value_algebraMap₃] at h0
    exact hg0 (by rw [h0, map_zero])
  · exact hP g hg hc ⟨mem_place_of_generic hP hg, 0, IntermediateField.zero_mem _, hs⟩

theorem pointField_push_rationalAutomorphism {C : Cv K Ω} {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) (P : C.CurvePlace₂) :
    C.ptF (k0 K k Ω) (B.HPlace.push (ka γ) P) = C.ptF (k0 K k Ω) P := by
  have hi := inv_mem_rationalAutomorphisms hγ
  unfold Cv.ptF
  congr 2
  ext a
  constructor
  · rintro ⟨f, hf, hfP, rfl⟩
    refine ⟨γ⁻¹ f, (hi f).1 hf, ?_, ?_⟩
    · have : (ka γ).σ.symm f ∈ P.1 := hfP
      simpa [ka, AlgEquiv.aut_inv] using this
    · have := vl_push_apply γ P (γ⁻¹ f)
      simp only [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at this
      rw [this]; simp [AlgEquiv.aut_inv]
  · rintro ⟨g, hg, hgP, rfl⟩
    refine ⟨γ g, (hγ g).1 hg, ?_, (vl_push_apply γ P g).symm⟩
    show (ka γ).σ.symm (γ g) ∈ P.1
    simpa [ka] using hgP

theorem genericPoint_pushforward {C : Cv K Ω} {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) {P : C.CurvePlace₂}
    (hP : C.IsGenericPointOver (k0 K k Ω) P) : C.IsGenericPointOver (k0 K k Ω) (B.HPlace.push (ka γ) P) := by
  have hi := inv_mem_rationalAutomorphisms hγ
  rintro f hf hnc ⟨hfP, a, ha, hlt⟩
  obtain ⟨g, rfl⟩ : ∃ g, γ g = f := ⟨γ⁻¹ f, by simp [AlgEquiv.aut_inv]⟩
  refine hP g ((hγ g).2 hf) (fun ⟨b, hb, hbg⟩ => hnc ⟨b, hb, by rw [← hbg, AlgEquiv.commutes]⟩)
    ⟨?_, a, ha, ?_⟩
  · have : (ka γ).σ.symm (γ g) ∈ P.1 := hfP
    simpa [ka] using this
  · have e : γ g - algebraMap Ω C.F a = γ (g - algebraMap Ω C.F a) := by
      rw [map_sub, AlgEquiv.commutes]
    rw [e] at hlt
    have h1 : ¬ (B.HPlace.push (ka γ) P).1.valuation (γ 1) ≤
        (B.HPlace.push (ka γ) P).1.valuation (γ (g - algebraMap Ω C.F a)) := by
      simpa using hlt
    rw [valuation_push_le_iff] at h1
    simpa using h1

end PadicSections.G.Mv
