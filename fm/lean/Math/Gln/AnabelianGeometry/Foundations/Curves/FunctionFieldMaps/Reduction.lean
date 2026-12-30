import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldMaps.PointFieldComparison

noncomputable section

open Classical

namespace PadicSections.G.CurveMapOnPlaces

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.CurveMapOnPlacesParts PadicSections.G.UnderlyingPlaceValue

theorem mp0_of (hF : FunctionFieldMapsFinite) (hU : PlaceBelowExists) (hX : Fix) (hR : Red) (hJR : CurveWithFormFifthStatement) : FunctionFieldMapProperties := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C C₁ hC hC₁ j hj
  have hinj : Function.Injective j := (j : C.F →+* C₁.F).injective
  have hsp := fun W => placeBelow_val_eq_comap hU hC hC₁ j W
  have hFL0 : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), j f ∈ C₁.FunctionSubfieldOver (k0 K k Ω) := by
    have hle : C.FunctionSubfieldOver (k0 K k Ω) ≤ (C₁.FunctionSubfieldOver (k0 K k Ω)).comap (j : C.F →+* C₁.F) := by
      apply Subfield.closure_le.mpr
      rintro x (hx | ⟨a, ha, rfl⟩)
      · refine Subfield.mem_comap.2 ?_
        exact hX p K k Ω hp hUm C₁ hC₁ (j x) (fun σ hσ => by
          rw [← hj σ hσ x, lift_fix hC σ hσ x (Subfield.subset_closure (Or.inl hx))])
      · refine Subfield.mem_comap.2 ?_
        show j (algebraMap Ω C.F a) ∈ _
        rw [AlgHom.commutes]
        exact Subfield.subset_closure (Or.inr ⟨a, ha, rfl⟩)
    exact fun f hf => hle hf
  have hFL : ∀ L : IntermediateField K Ω, k0 K k Ω ≤ L → ∀ f ∈ C.FunctionSubfieldOver L, j f ∈ C₁.FunctionSubfieldOver L := by
    intro L hL
    have hle : C.FunctionSubfieldOver L ≤ (C₁.FunctionSubfieldOver L).comap (j : C.F →+* C₁.F) := by
      apply Subfield.closure_le.mpr
      rintro x (hx | ⟨a, ha, rfl⟩)
      · exact Subfield.mem_comap.2 (functionsOver_mono₂ C₁ hL (hFL0 x (Subfield.subset_closure (Or.inl hx))))
      · refine Subfield.mem_comap.2 ?_
        show j (algebraMap Ω C.F a) ∈ _
        rw [AlgHom.commutes]
        exact Subfield.subset_closure (Or.inr ⟨a, ha, rfl⟩)
    exact fun f hf => hle hf
  have hgp : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) → ∀ W : C₁.CurvePlace₂,
      und j (C₁.gp σ W) = C.gp σ (und j W) := by
    intro σ hσ W
    apply Subtype.ext
    ext x
    rw [hsp (C₁.gp σ W)]
    change (C₁.lift σ).σ.symm (j x) ∈ W.1 ↔ (C.lift σ).σ.symm x ∈ (und j W).1
    rw [hsp W]
    change _ ↔ j ((C.lift σ).σ.symm x) ∈ W.1
    have : (C₁.lift σ).σ.symm (j x) = j ((C.lift σ).σ.symm x) := by
      apply (C₁.lift σ).σ.injective
      rw [RingEquiv.apply_symm_apply, ← hj σ hσ, RingEquiv.apply_symm_apply]
    rw [this]
  refine ⟨hF Ω C.F C₁.F hC.1 hC₁.1 j, hsp, ?_, hFL, hgp, ?_, ?_⟩
  · intro f hf
    refine hX p K k Ω hp hUm C hC f (fun σ hσ => hinj ?_)
    rw [hj σ hσ f]
    exact lift_fix hC₁ σ hσ (j f) hf
  · intro s u rd rp u₁ rd₁ rp₁ hs h1 h2 W
    exact hR p K k Ω hp hUm C C₁ hC hC₁ j hj s u rd rp u₁ rd₁ rp₁ hs h1 h2 W
  · intro T π hπ W y hy
    obtain ⟨h1, h2, h3⟩ := hπ (und j W) y hy
    refine ⟨le_trans h1 (pointField_le_of_comap j hFL0 (und j W) W (hsp W)), ?_, ?_⟩
    · intro σ hσ
      show π (und j (C₁.gp σ W)) = _
      rw [hgp σ hσ W]; exact h2 σ hσ
    · intro s u₁ rd₁ rp₁ hs hR₁
      obtain ⟨u, rd, rp, hRj⟩ := hJR p K k Ω hp hUm C hC s hs
      show π (und j (rp₁ W)) = _
      rw [hR p K k Ω hp hUm C C₁ hC hC₁ j hj s u rd rp u₁ rd₁ rp₁ hs hRj hR₁ W]
      exact h3 s u rd rp hs hRj

end PadicSections.G.CurveMapOnPlaces
