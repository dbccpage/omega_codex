import Gln.ArtinConjecture.GaloisFields.Statements.Germs.ContinuousJetModels

open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.InertiaProjectorUpToConjugation ArtinGalois.JetResidueLattice ArtinGalois.ContinuousJetModels
set_option autoImplicit false

theorem ArtinGalois.ContinuousJetModels.integralRepOfContinuousLattice_holds : ArtinGalois.ContinuousJetModels.IntegralRepOfContinuousLattice := by
  unfold ArtinGalois.ContinuousJetModels.IntegralRepOfContinuousLattice
  intro hex hR2 hlat U V A _ _ _ hJ π hπ
  obtain ⟨ρ, hρ⟩ := hex U V A hJ π hπ
  exact hlat U V A hJ π hπ ρ hρ (hR2 U V A hJ π hπ ρ hρ)
