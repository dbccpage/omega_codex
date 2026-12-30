import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.ProductsOverExtensions
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ProductsAlongOneStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem main : RecurrencesAndSeparation.PlacesOverLevelProperties → RecurrencesAndSeparation.St_cs → St_9b := by
  intro ov cs liftingCondition k _ _ hk T k' _ _ _ hc N S hS
  have hR : Reach k' := by
    haveI := hc
    rcases (cs k).2 0 T k' with ⟨hg, hs⟩ | h
    · intro 𝒯 h1 h2
      haveI := hg
      exact h2 k k' hs (hk 𝒯 h1 h2)
    · haveI : Module.Finite k k' := Module.Finite.of_restrictScalars_finite ℚ k k'
      have := Module.finrank_pos (R := k) (M := k')
      omega
  exact (liftingCondition k').2 hR S (ov.2.2.2.2 k' N S hS)

end GeneralLinearForms.Proofs₂.ProductsAlongOneStep
