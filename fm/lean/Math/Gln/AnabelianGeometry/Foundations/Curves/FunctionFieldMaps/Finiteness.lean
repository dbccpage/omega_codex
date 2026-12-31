import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldMaps.PlaceBelow

noncomputable section

open Classical

namespace PadicSections.G.CurveMapFinite

open PadicSections.G.UnderlyingPlaceExists

theorem fin_holds : CurveMapOnPlacesParts.FunctionFieldMapsFinite := by
  intro Ω F E _ _ _ _ _ hF hE j
  obtain ⟨S, hS⟩ := hE.1
  have hint : ∀ s ∈ (S : Set E), IsIntegral j.fieldRange s := fun s _ =>
    (alg_over hF hE j s).isIntegral
  have hfd : FiniteDimensional j.fieldRange (IntermediateField.adjoin j.fieldRange (S : Set E)) :=
    IntermediateField.finiteDimensional_adjoin hint
  have htop : IntermediateField.adjoin j.fieldRange (S : Set E) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have h1 : IntermediateField.adjoin Ω (S : Set E) ≤
        (IntermediateField.adjoin j.fieldRange (S : Set E)).restrictScalars Ω :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin j.fieldRange _)
    have : z ∈ IntermediateField.adjoin Ω (S : Set E) := by rw [hS]; trivial
    exact h1 this
  have hfd' : FiniteDimensional j.fieldRange (⊤ : IntermediateField j.fieldRange E) := htop ▸ hfd
  have hfin : Module.Finite j.fieldRange E :=
    (IntermediateField.topEquiv (F := j.fieldRange) (E := E)).toLinearEquiv.finiteDimensional
  have h2 : (algebraMap j.fieldRange E).Finite := RingHom.finite_algebraMap.2 hfin
  have h3 : ((AlgEquiv.ofInjectiveField j).toRingEquiv.toRingHom : F →+* j.fieldRange).Finite :=
    RingHom.Finite.of_surjective _ (AlgEquiv.ofInjectiveField j).surjective
  have : (j : F →+* E) =
      (algebraMap j.fieldRange E).comp (AlgEquiv.ofInjectiveField j).toRingEquiv.toRingHom :=
    RingHom.ext fun _ => rfl
  rw [this]
  exact h2.comp h3

end PadicSections.G.CurveMapFinite
