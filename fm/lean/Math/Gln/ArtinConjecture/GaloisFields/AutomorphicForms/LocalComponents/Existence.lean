import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.KirillovWitnesses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Existence02
set_option autoImplicit false
open NumberField
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.Uw.locExM_holds : ArtinGalois.AutomorphicHeckeAnalysis.Uw.LocExM := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Uw.LocExM
  intro k _ _ Tw n i τ w hN
  obtain ⟨f, hf⟩ : ∃ f, Tw.Member i.1 τ.1 f := by
    obtain ⟨t, -, hF⟩ := i.2.2
    have h : τ.1 ∈ {t' ∈ Tw.Floor i.1 | ArtinGalois.PW.SameFam Tw i.1 t t'} := hF ▸ τ.2.1
    exact h.1
  obtain ⟨m, hm, φ, hφ⟩ := f
  have hn : m = 2 * n + 1 := hf.1.1.trans hN
  subst hn
  obtain ⟨σ, hσ⟩ := ArtinGaloisProofs.LocalComponentExistence₂.loc_ex ⟨2 * n + 1, hm, φ, hφ⟩ hf.1.2.2.1 w
  exact ⟨φ, σ, ⟨hφ, hf⟩, hσ⟩
