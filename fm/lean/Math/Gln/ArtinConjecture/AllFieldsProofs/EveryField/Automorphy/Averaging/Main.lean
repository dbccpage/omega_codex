import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Averaging.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto.AverageP

theorem averageJ_holds : ArtinAllFieldsProofs.EfAuto.CohomologyComparison.LevelAveraging₂.AverageJ := by
  intro hK hC hL p N _ E _ X T J hT hco
  obtain ⟨m, hm, le, fin⟩ := hL p N E X T J hT hco
  refine ⟨m, hm, fun σ d W' Sj _ aP aJ sP sJ n t h x => ?_⟩
  exact hK (ArtinAllFieldsProofs.EfAuto.CohomologyComparison.dualTwistLevel (N := N) X T J).K (AutomorphicCohomology.principalLevel₂ N m).K le fin aJ aP
    (fun t' => hC E N Sj _ _ le aJ aP sJ sP (Fin d → ℂ) t') _ _ n t h x

end ArtinAllFieldsProofs.EfAuto.AverageP
