import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.RankInduction
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

theorem weightBalancedTopDegreeCuspidal_of_step_of_top (hS : BalancedInductionStep) (hT : BalancedTopDegree) : WeightBalancedTopDegreeCuspidal := by
  intro E _ _ N hN wt V _ _ ρ L S T _ _ a θ s k hW hL hs hD hB hk
  obtain ⟨w, hw⟩ := hB
  have hall := parBAll_of hS hT
  exact (hT E N hN (fun σ _ => hall E N hN σ)).2 wt V ρ L S T a θ s k w hW hL hs hD hw hk

end ArtinAllFieldsProofs.P3_11
