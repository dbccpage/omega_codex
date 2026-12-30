import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.SphericalVector
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Existence
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField
open scoped Classical
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.SphericalVectorExistence.inertSphericalVector_exists : ArtinGalois.AutomorphicHeckeAnalysis.SphericalVectorExistence.I4b := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SphericalVectorExistence.I4b ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor.I4
  intro hEx _ _ _ _ _ _ _ hH
  intro k _ _ k' L K _ _ hS T gc _ g n O _
  refine ⟨0, fun κ _ Tw hN S hY v hv h i τ π hM => ⟨?_, ?_⟩⟩
  · obtain ⟨φ, σ, hmf, hl⟩ := ArtinGalois.AutomorphicHeckeAnalysis.Uw.locExM_holds k Tw n i τ (g.Qi v h).w hN
    exact ⟨φ, σ, hmf, hl⟩
  · intro φ σ hmf hl
    have hex : ∃ x, ArtinGalois.AutomorphicHeckeAnalysis.L12.EOk S x := hY.2
    have hT : ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S = hex.choose.2 := by
      unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.T0; rw [dif_pos hex]
    have hx := hex.choose_spec
    have hvS : v ∉ (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).S := (Finset.mem_sdiff.1 hv).2
    have hwv : (g.Qi v h).w = v.1 := (g.hi v h).1
    have hwS : (g.Qi v h).w ∉ Tw.S := by
      rw [hwv]; intro hc; exact hvS (Finset.mem_subtype.2 hc)
    have hgen : σ.Generic := ArtinGaloisProofs.LocalFrobeniusRoots.genIn k (2 * n + 1) φ (g.Qi v h).w σ hmf.1 hl
    have hsph := ArtinGaloisProofs.SphericalVectorExistence₂.sph_vec hH.2.2.2.2.2.2.1 hmf (g.Qi v h).w hwS σ hl
    obtain ⟨D, -, hnorm⟩ := hx.2.2.2.2.2.2 i 0 (by intro p hp; simp at hp)
    have hψ : ∀ z, (g.Z (2 * n + 1)).ψl (g.Qi v h).w z = (g.Qi v h).Dx.ψ z := by
      intro z
      rw [(g.hi v h).2.2.2 z]
      show (g.Z (2 * n + 1)).ψ _ = _
      rw [g.hψ.1]
      rfl
    refine hEx _ _ g.G (g.Qi v h) (2 * n) σ _ hgen hsph ?_ ?_
    · rw [hT]
      exact hx.2.2.2.1.map (by simp)
    · intro a b hab
      have hw : (g.Qi v h).w ∈ ({v.1, ArtinGalois.PW.conjOf v.1} : Finset (RamanujanSelberg.Pl k)) := by
        rw [hwv]; exact Finset.mem_insert_self _ _
      obtain ⟨h1, y, hy, hy1⟩ := hnorm v hvS _ hw a b hab
      rw [hT]
      refine ⟨fun z hz => ?_, y, hy, ?_⟩
      · rw [← hψ]; exact h1 z hz
      · rw [← hψ]; exact hy1
