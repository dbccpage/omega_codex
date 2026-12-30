import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.PeriodImpliesMember
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaComponents.LocalTransfer
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.ComponentsAtRamifiedPlaces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section

open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalComponents in
theorem ArtinGaloisProofs.LocalComponentTransfer.assemble (hI : ThetaComponentIso) (hS : ThetaComponentSmooth) :
    ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness.ThetaComponentsAtSOfInputs := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness.ThetaComponentsAtSOfInputs ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness.ThetaComponentsEllipticAtS
  intro hSC hSL hST hU hTU hIn hTr hSat hFC
  unfold ForallGlobalChoices ForallTwistData
  intro k _ _ k' L K _ _ hSt T gc hB g n O hn
  obtain ⟨κ₁, h1⟩ := hI hSC hSL hST hU hTU hIn hTr hSat hFC k k' L K hSt T gc hB g n O hn
  obtain ⟨κ₂, h2⟩ := hS hSC hSL hST hU hTU hIn hTr hSat hFC k k' L K hSt T gc hB g n O hn
  refine ⟨max κ₁ κ₂, fun κ hκ Tw hTw S t ht i J φ a hD j hj => ?_⟩
  have iso := h1 κ (le_of_max_le_left hκ) Tw hTw S t ht i J φ a hD j hj
  have sm := h2 κ (le_of_max_le_right hκ) Tw hTw S t ht i J φ a hD j
  obtain ⟨t₀, ht₀, hcl⟩ := i.2.2
  obtain ⟨f₀, hm⟩ := id ht₀
  have hf₀ : f₀.n = Tw.N := hm.1.1
  have hf : (form (2 * n + 1) (Nat.succ_pos _) (φ j) hj).n = Tw.N := hTw.symm
  have iso₀ := iso t₀ ht₀ hcl f₀ hf₀ hf hm
  refine ⟨fun w hw => ?_, fun w hw => ?_, iso⟩
  · have hwS : w ∈ Tw.S := Finset.mem_union_left _ hw
    obtain ⟨σ, σ', hσ, hσ', hI'⟩ := iso₀ w hwS
    exact ArtinGaloisProofs.LocalComponentTransfer.ell_tr hSL i.1 Tw.N w f₀ _ hf₀ hf σ σ' hσ hσ' hI' (sm w hwS) (hm.2.2.2.1 w hw)
  · have hwS : w ∈ Tw.S := Finset.mem_union_right _ hw
    obtain ⟨σ, σ', hσ, hσ', hI'⟩ := iso₀ w hwS
    exact ⟨ArtinGaloisProofs.LocalComponentTransfer.cond_tr hSL Tw.e₀ Tw.N w f₀ _ hf₀ hf σ σ' hσ hσ' hI' (sm w hwS) (hm.2.2.2.2 w hw).1,
      ArtinGaloisProofs.LocalComponentTransfer.sc_tr Tw.N w f₀ _ hf₀ hf σ σ' hσ hσ' hI' (hm.2.2.2.2 w hw).2⟩
