import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldMaps.PointFieldComparison
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldMaps.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldMaps.FixedField
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction

noncomputable section

open Classical

namespace PadicSections.G.CurveMapReduction

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.CurveMapOnPlacesParts PadicSections.G.UnderlyingPlaceValue

theorem red_of (hJ8 : J8) : Red := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C C₁ hC hC₁ j hj s u rd rp u₁ rd₁ rp₁ hs hR hR₁ W
  have hsp := fun W => placeBelow_val_eq_comap PadicSections.G.UnderlyingPlaceExists.placeBelow_statement_holds hC hC₁ j W
  have hX := PadicSections.G.CurveMapFixed.fix_holds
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
  have h8 := hJ8 p K k Ω hp hUm C hC s u rd rp hs hR
  have h8₁ := hJ8 p K k Ω hp hUm C₁ hC₁ s u₁ rd₁ rp₁ hs hR₁
  symm
  apply (h8.1 (und j W) (und j (rp₁ W))).2
  intro f hf hfX
  have hfX' : j f ∈ (rp₁ W).1 := by
    rw [hsp] at hfX; exact ValuationSubring.mem_comap.1 hfX
  have h := ((h8₁.1 W (rp₁ W)).1 rfl) (j f) (hFL0 f hf) hfX'
  refine ⟨by rw [hsp]; exact ValuationSubring.mem_comap.2 h.1, ?_⟩
  rw [value_eq_value_comap j (und j W) W (hsp W) f, value_eq_value_comap j (und j (rp₁ W)) (rp₁ W) (hsp _) f]
  exact h.2

end PadicSections.G.CurveMapReduction
