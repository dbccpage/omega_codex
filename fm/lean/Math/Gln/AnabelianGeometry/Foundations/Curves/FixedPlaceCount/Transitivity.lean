import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaceCount.Statement
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.Trace

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open B GeometricTowerFields

theorem liftsTransitiveOnValuationRings_holds : LiftsTransitiveOnValuationRings := by
  intro p K _ L' hLL Γ _ lift U hUL hcov x x' hxx
  obtain ⟨w, hw⟩ := PlaceExtensionTrace.ext_holds L' (HE.Cl K) (algebraMap L' (HE.Cl K)) x
  obtain ⟨w', hw'⟩ := PlaceExtensionTrace.ext_holds L' (HE.Cl K) (algebraMap L' (HE.Cl K)) x'
  have hm : ∀ a : L', (a : HE.Cl K) ∈ w ↔ a ∈ x := fun a => by rw [← hw]; rfl
  have hm' : ∀ a : L', (a : HE.Cl K) ∈ w' ↔ a ∈ x' := fun a => by rw [← hw']; rfl
  have hc : w.comap (LL p K).val.toRingHom = w'.comap (LL p K).val.toRingHom := by
    ext y
    simp only [ValuationSubring.mem_comap]
    have e : ((IntermediateField.inclusion hLL y : L') : HE.Cl K) = (y : HE.Cl K) := rfl
    change (y : HE.Cl K) ∈ w ↔ (y : HE.Cl K) ∈ w'
    rw [← e, hm, hm']
    have := congrArg (fun V : ValuationSubring (LL p K) => y ∈ V) hxx
    simpa [ValuationSubring.mem_comap] using this
  obtain ⟨g, hgLL, hgw⟩ := valuationSubringsConjugate_holds K (LL p K) w w' hc
  have hgbar : g ∈ HE.barPart p ⊤ := by
    refine ⟨Subgroup.mem_top _, fun c hc => hgLL c ?_⟩
    exact IntermediateField.subset_adjoin K _ (Subfield.subset_closure hc)
  obtain ⟨γ, hγ⟩ := hcov g hgbar
  refine ⟨γ, fun a b hab => ?_⟩
  have hu := hUL _ hγ (a : HE.Cl K) a.2
  have hga : g (a : HE.Cl K) = (b : HE.Cl K) := by
    have e : g = lift γ * ((lift γ)⁻¹ * g) := by group
    rw [e, AlgEquiv.mul_apply, hu, hab]
  rw [← hm, ← hm', ← hgw]
  show (a : HE.Cl K) ∈ w ↔ g.symm (b : HE.Cl K) ∈ w
  rw [← hga, AlgEquiv.symm_apply_apply]

end FunctionFieldLFunctionRoots
end G
end PadicSections
