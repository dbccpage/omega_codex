import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.DiscreteValuationExtension.NoetherianOverring
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.TraitExistence
open IsLocalRing

theorem exists_dominating_discreteValuationRing (D : Type) [CommRing D] [IsDomain D] [IsNoetherianRing D] [IsLocalRing D] [Ring.DimensionLEOne D]
    (h : ¬ IsField D) :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V) (g : D →+* V),
      Function.Injective g ∧ IsLocalHom g := by
  classical
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap D (FractionRing D))
  have : IsNoetherianRing V.toSubring := IntermediateRingNoetherian.isNoetherianRing_of_between V.toSubring hV
  have : ValuationRing V.toSubring := inferInstanceAs (ValuationRing V)
  have : IsLocalRing V.toSubring := inferInstanceAs (IsLocalRing V)
  set g : D →+* V.toSubring := (algebraMap D (FractionRing D)).codRestrict V.toSubring hV with hg
  have ginj : Function.Injective g := fun a b hab =>
    IsFractionRing.injective D (FractionRing D) (congrArg Subtype.val hab)
  have hnf : maximalIdeal V.toSubring ≠ ⊥ := by
    have hm : maximalIdeal D ≠ ⊥ := fun h' => h (isField_iff_maximalIdeal_eq.2 h')
    obtain ⟨m, hmm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
    intro hbot
    have hnu : ¬ IsUnit (g m) := fun hu => (mem_maximalIdeal m).1 hmm (isUnit_of_map_unit g m hu)
    have hgm : g m ∈ maximalIdeal V.toSubring := (mem_maximalIdeal _).2 hnu
    rw [hbot, Submodule.mem_bot] at hgm
    exact hm0 (ginj (by rw [hgm, map_zero]))
  have : IsDiscreteValuationRing V.toSubring := { not_a_field' := hnf }
  exact ⟨V.toSubring, inferInstance, inferInstance, inferInstance, g, ginj, hloc⟩

end ArtinAllFieldsProofs.TraitExistence
