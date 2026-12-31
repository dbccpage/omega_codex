import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerStatements
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.IntermediateFieldCriterion

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

theorem twParamOff_iff_isUnramifiedOffPlaces {K F AA : Type} [Field K] [Field F] [Algebra K F] [Field AA]
    [Algebra F AA] [Algebra K AA] [IsScalarTower K F AA] (S : Set (HPlace K F))
    (E : IntermediateField F AA) : twParamOff K F AA S E ↔ IsUnramifiedOffPlaces S E := by
  constructor
  · intro h W V hV hVW t ht
    have hk : ∀ c : K, algebraMap F E (algebraMap K F c) ∈ W.1 := fun c => by
      rw [← IsScalarTower.algebraMap_apply]
      exact W.2.1 c
    have hS : ¬ twOverSet K F S E W.1 := by
      rintro ⟨V', hV'S, hV'⟩
      have hVV : V' = V := Subtype.ext (hV'.symm.trans hVW.symm)
      exact hV (hVV ▸ hV'S)
    exact h W.1 W.2.2 hk hS V hVW.symm t ht
  · intro h W hW hk hS V hWV t ht
    have hK : ∀ c : K, algebraMap K E c ∈ W := fun c => by
      rw [IsScalarTower.algebraMap_apply K F E]
      exact hk c
    have hV : V ∉ S := fun hVS => hS ⟨V, hVS, hWV⟩
    exact h ⟨W, hK, hW⟩ V hV hWV.symm t ht

theorem trivial_inertia_iff_unramified : TrivialInertiaIffUnramified := by
  intro K F AA _ _ _ _ _ _ _ l hK hF _ _ S E hfin hgal _
  haveI := hK
  haveI := hfin
  haveI := hgal
  exact (unramifiedOff_iff_parameterOff_of_isGalois hF S E).trans (twParamOff_iff_isUnramifiedOffPlaces S E)

end G
end PadicSections
