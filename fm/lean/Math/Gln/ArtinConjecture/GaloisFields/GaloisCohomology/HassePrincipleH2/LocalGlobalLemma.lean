import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.HassePrinciple

set_option autoImplicit false

open ArtinGalois.Data

theorem ArtinGalois.BNodes7.localGlobalCohomologyOfParts_holds : ArtinGalois.BNodes7.LocalGlobalCohomologyOfParts := by
  unfold ArtinGalois.BNodes7.LocalGlobalCohomologyOfParts
  intro ha hb
  intro F hF l hl d ρ h1 h2 h3
  exact ⟨ha F hF l hl d ρ h1 h2 h3, hb F hF l hl d ρ h1 h2 h3⟩
