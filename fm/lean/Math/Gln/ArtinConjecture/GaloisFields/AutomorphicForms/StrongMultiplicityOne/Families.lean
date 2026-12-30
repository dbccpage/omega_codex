import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.LocalParameterMatching
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalParameters.SumParameterComparison
set_option autoImplicit false
open LocalCorrespondence (lf)

theorem ArtinGalois.CharacterRestrictionTraces.sameFamN_holds : ArtinGalois.CharacterRestrictionTraces.SameFamN := by
  unfold ArtinGalois.CharacterRestrictionTraces.SameFamN ArtinGalois.CharacterRestrictionTraces.SameFamL
  intro hT _ a ε r hL E _ S S' ψ ψ' hS hS' hA hψ hψ'
  obtain ⟨e, he⟩ := hT.smo E S S' hS.2 hS'.2 hA
  have hD := ArtinGalois.BrauerParameterFamilies.sumParameterComponentOfInputs_holds hT a ε r hL E
  have key : ∀ v, ∃ h : ψ.n = ψ'.n, (h ▸ ψ.fin v : LocalCorrespondence.WD (lf v) ψ'.n).Iso (ψ'.fin v) := fun v =>
    (hD S ψ hS.2 hψ v).2 _ _
      (ArtinGaloisProofs.sameFam.sumParameter_of_strong_multiplicity_one r v S S' hS.2 hS'.2 e he _ ((hD S' ψ' hS'.2 hψ' v).1))
  have : Infinite (RamanujanSelberg.Pl E) := ArtinGaloisProofs.e_e51.infinite_places₄ E
  obtain ⟨h, -⟩ := key (Classical.arbitrary _)
  exact ⟨h, fun v => (key v).2⟩
