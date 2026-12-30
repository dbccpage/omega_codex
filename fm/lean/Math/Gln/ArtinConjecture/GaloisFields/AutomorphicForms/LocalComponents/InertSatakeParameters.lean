import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.InertEigenvalues
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.HeckeEigenfunction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.InertPoint
set_option autoImplicit false
open scoped Classical
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.InertEigenvalueMatching.linkU2_holds : ArtinGalois.AutomorphicHeckeAnalysis.InertEigenvalueMatching.LinkU2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.InertEigenvalueMatching.LinkU2
  intro _ _ _ _ _ _ _ hH k _ _ k' L K _ _ hS T gc hB g n O hn
  refine ⟨0, fun κ _ Tw hN S _ v hv h i τ π _ φ σ hMF hLoc W hW => ?_⟩
  have hMS : ArtinGalois.PW.MemShape := hH.2.2.2.2.2.2.2.2.1
  obtain ⟨hφ, hmem⟩ := hMF
  have hvS : v.1 ∉ Tw.S := by
    have hv2 := (Finset.mem_sdiff.1 hv).2
    intro hc
    exact hv2 (Finset.mem_subtype.2 hc)
  have hw : (g.Qi v h).w = v.1 := (g.hi v h).1
  have hconj : ArtinGalois.PW.conjOf v.1 = v.1 := not_not.1 h
  have hfl : τ.1 ∈ Tw.Floor i.1 := ⟨_, hmem⟩
  obtain ⟨hu, -, hsh⟩ := hMS k Tw n i.1 hB hN τ.1 hfl v.1 hvS
  obtain ⟨α, hroots, hms⟩ := ArtinGaloisProofs.UnramifiedWhittakerComponent.point_inert Tw n i τ.1 v h hu (hsh hconj)
  refine ⟨α, hroots, fun j => hu _ (hms ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)), ?_⟩
  have hw' : (g.Qi v h).w ∉ Tw.S := hw ▸ hvS
  have hsat : RamanujanSelberg.Sat (g.Qi v h).w φ (ArtinGalois.PW.satAt Tw τ.1 v.1) := by
    have hs := hmem.2.2.1 ⟨(g.Qi v h).w, hw'⟩
    have e : (⟨(g.Qi v h).w, hw'⟩ : {w // w ∉ Tw.S}) = ⟨v.1, hvS⟩ := Subtype.ext hw
    unfold ArtinGalois.PW.satAt
    rw [dif_pos hvS, ← e]
    exact hs
  obtain ⟨hWh, hK, h1⟩ := hW
  exact ArtinGaloisProofs.UnramifiedWhittakerComponent.hecke_eig (Nat.succ_pos _) hφ hsat hLoc hWh _ (by rw [h1]; exact one_ne_zero) hK α hms
