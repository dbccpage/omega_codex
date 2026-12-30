import Gln.ArtinConjecture.GaloisFields.RealGroups.TorusWeightVector.PrincipalSeries
import Gln.Functoriality.SmallRank.RealGroups.Capelli.KFiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

theorem ArtinGalois.HarmonicFormComparison.onePlaceOfC_holds : ArtinGalois.HarmonicFormComparison.OnePlaceOfC := by
  unfold ArtinGalois.HarmonicFormComparison.OnePlaceOfC ArtinGalois.HarmonicFormComparison.OnePlaceC
  intro hKS hPL K _ _ N Pi w0 k u _ hpar _ P hP M hMfd hMfin hMK hM0
  have hcont : ∀ F ∈ M, Continuous F := fun F hF => ((AutomorphicRepresentationsGL.inv K (Fin N) Pi).2.2.1 F (hMfin F hF).1).1
  have htor : ∀ t, ArtinGalois.HarmonicFormComparison.IsInDiagonalUnitaryTorus t → ∀ F ∈ M, SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) F ∈ M := fun t ht F hF => hMK t ht.1 F hF
  have hS : ∀ φ ∈ {φ | ∃ (a : Fin N → ℤ × ℂ) (T : (GL (Fin N) ℂ → ℂ) →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ)),
      Pi.parC w0 = Finset.univ.val.map a ∧
      AutomorphicRepresentationsGL.IsGK (Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2)) ∧
      AutomorphicRepresentationsGL.IsGKModuleMap (AutomorphicRepresentationsGL.jC w0) (Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2)) Pi.1 T ∧
      φ ∈ (Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2)).map T},
      ∃ Q, ArtinGaloisProofs.OnePlaceTorusProjection.IsImageOfWeightVectorSpace w0 k Q ∧ φ ∈ Q := by
    rintro φ ⟨a, T, hpa, hGK, hGKM, hφ⟩
    obtain ⟨f, hf, rfl⟩ := hφ
    have hmap : Finset.univ.val.map (fun i => (a i).1) = Finset.univ.val.map k := by
      have h1 := congrArg (Multiset.map Prod.fst) (hpa.symm.trans hpar)
      rw [Multiset.map_map, Multiset.map_map] at h1
      exact h1
    obtain ⟨σ, hσ⟩ := ArtinGaloisProofs.OnePlaceTorusProjection.perm_of_map _ _ hmap
    obtain ⟨hG, hfW, hWP⟩ := ArtinGaloisProofs.OnePlaceTorusProjection.goodW hPL k a σ hσ hGK f hf
    exact ⟨_, ⟨_, T, hG, fun g hg t ht => (hGKM g (hWP hg)).2.1 t ht, rfl⟩, Submodule.mem_map_of_mem hfW⟩
  haveI := hMfd
  obtain ⟨F, hFM, hF0, hFw⟩ := ArtinGaloisProofs.OnePlaceTorusProjection.exists_weight_vector_of_isUnitaryGroupStable w0 k hKS _ hS M
    (fun F hF => (RamanujanSelberg.stdS K N Pi).2 w0 (hMfin F hF)) hMK hM0
  refine ⟨F, hFM, ?_⟩
  rw [(hP M hMfd hcont htor).2.2.1 F hFM (fun t ht => hFw t ht)]
  exact hF0
