import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.IsobaricSums
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TransfersTransitivity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem main : RecurrencesAndSeparation.PlacesOverLevelProperties → St_a0 → AutomorphicSumClosureProperties → LiftsOfSumsAreSums → InductionsOfSumsAreSums → SystemLiftsInTowers → SystemInductionsInTowers → St_tr := by
  intro hov ha0 ha0r haR haI hiR hiI k K L _ _ _ _ _ _ _ _ _ _ h1 h2 N S S'' hS hS''
  obtain ⟨o1, o2, o3, -, -⟩ := hov
  obtain ⟨S', hS'⟩ := o1 K N hS.1 (o2 K L N hS''.2.1)
  have s1 := h1 N S S' hS hS'
  have s2 := h2 N S' S'' hS' hS''
  have v1 := o3 k K N S S' hS hS'
  have v2 := o3 K L N S' S'' hS' hS''
  refine ⟨fun f a hp => ?_, fun f b hp => ?_⟩
  · have A0 : Aut S a := (ha0r k S).2.2.1 a ⟨f, hp⟩
    have A2 := haR K L S' S'' _ s2 v2 (haR k K S S' a s1 v1 A0)
    rw [hiR] at A2
    exact (ha0 L S'' _).1 A2
  · have A0 : Aut S'' b := (ha0r L S'').2.2.1 b ⟨f, hp⟩
    have A2 := haI k K S S' _ s1 v1 (haI K L S' S'' b s2 v2 A0)
    rw [hiI] at A2
    exact (ha0 k S _).1 A2

end GeneralLinearForms.Proofs₂.TransfersTransitivity
