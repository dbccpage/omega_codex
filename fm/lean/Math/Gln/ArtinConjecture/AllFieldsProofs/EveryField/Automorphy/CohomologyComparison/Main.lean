import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.LevelStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.CohomologyComparison
open ArtinAllFields.Ch ArtinAllFields.Cx CategoryTheory

theorem _root_.ArtinAllFieldsProofs.EfAuto.br.CohBridgeJ_holds : CohBridgeJ := by
  intro hD hA hS p N _ E _ X T J W ιc hT hJ hW σ hσ
  obtain ⟨m, hm, hav⟩ := hA p N E X T J hT hJ
  obtain ⟨d, W', hW', hdt⟩ := hD p N E X T J W ιc hT hJ hW σ hσ
  refine ⟨m, d, W', hW', hm, ?_⟩
  intro Sj ι v k hv hvT hTS hs hl a ha n t hkill
  obtain ⟨aJ, haJ⟩ := hS p N E X T J Sj hT hJ hTS
  exact hdt Sj ι v k hv hvT hTS hs hl aJ haJ n t
    (hav σ d W' Sj hTS a aJ ha haJ n (psi (N := N) Sj v k t) hkill)

end ArtinAllFieldsProofs.EfAuto.CohomologyComparison
