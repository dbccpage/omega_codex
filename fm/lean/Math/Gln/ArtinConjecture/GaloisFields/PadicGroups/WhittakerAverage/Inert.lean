import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerAverage.LeftEquivariance
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter Metric SymplecticTransfer
open scoped Classical Topology ComplexConjugate
noncomputable section
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitInversionFormula ArtinGaloisProofs.WhittakerUnipotentIntegral₂ ArtinGaloisProofs.a5x_one ArtinGaloisProofs.InertMirabolicAverage

theorem ArtinGalois.AutomorphicHeckeAnalysis.RightEquivariantAveraging.localAverageSpecial_holds : ArtinGalois.AutomorphicHeckeAnalysis.RightEquivariantAveraging.LocalAverageSpecial := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.RightEquivariantAveraging.LocalAverageSpecial
  intro x D r' σ hgen V hV hVc hVm P0 hP0 hP0c hO μ0 hprob hnull hinv W hW
  obtain ⟨m₀, hm₀⟩ := (ArtinGalois.EllipticWhittakerLocal.avg_holds : AvgSt) x D r' σ hgen P0 hP0c hO μ0 hprob hnull hinv W hW
  refine ⟨m₀, fun m hm1 hm2 => ?_⟩
  obtain ⟨hmem, hsupp, hconst, hor⟩ := hm₀ m hm1 hm2
  set Ws := latticeAveragedWhittaker D μ0 m W with hWs
  have hPm : ∀ p ∈ P0, IsMirabolic₂ p := fun p hp => by
    have : p ∈ (P0 : Set (x.G (r' + 1))) := hp
    rw [hP0] at this; exact this.2
  have hPV : ∀ p ∈ P0, p.val ∈ V := fun p hp => by
    have : p ∈ (P0 : Set (x.G (r' + 1))) := hp
    rw [hP0] at this; exact this.1
  rcases hor with hz | hne
  · left
    refine kirillov_injective_inv_character D σ hgen Ws hmem fun g => ?_
    rw [ev_d1_eq_apply_Mb, ← ev_mirab Ws g 0]; exact hz g 0
  · right
    have hG : Good D.ψ⁻¹ Ws := good_of_mem hmem
    have hkne : kirillovInnerProduct D Ws Ws ≠ 0 := kirillovInnerProduct_self_ne_zero₂ D hG P0 hP0c hPm hO hsupp hconst hne
    set a : ℂ := conj (Ws 1) / kirillovInnerProduct D Ws Ws with ha_def
    have ha : a ≠ 0 := div_ne_zero ((map_ne_zero _).2 hne) hkne
    refine ⟨a⁻¹, a • Ws, ?_, ?_, ?_⟩
    · obtain ⟨Λ, v, hΛ, e⟩ := hmem
      refine ⟨a • Λ, v, fun u hu1 hu2 b => ?_, ?_⟩
      · simp only [LinearMap.smul_apply, smul_eq_mul, hΛ u hu1 hu2 b]; ring
      · rw [e]; funext g; simp
    · refine ⟨fun h c hne' => ?_, fun h c hin => ?_, ?_, ?_⟩
      · have h2 : LocalCorrespondence.ev Ws (mirabolicMatrix h.val c) ≠ 0 := by
          rw [ev_smul'] at hne'; exact right_ne_zero_of_mul hne'
        obtain ⟨u, p, hu, hp, he⟩ := hsupp h c h2
        exact ⟨u, p.val, hu, hPV p hp, he⟩
      · have hP : MirabolicElement₂ h c ∈ P0 := by
          have : MirabolicElement₂ h c ∈ (P0 : Set (x.G (r' + 1))) := by
            rw [hP0]; exact ⟨by rw [Mb_val_eq_B4, ← mirab_eq]; exact hin, mir_Mb_apply h c⟩
          exact this
        rw [ev_smul', ev_mirab, Pi.smul_apply, smul_eq_mul, hconst _ hP]
      · rw [Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero ha hne
      · rw [kirillovInnerProduct_smul_smul, Pi.smul_apply, smul_eq_mul]
        calc a * conj a * kirillovInnerProduct D Ws Ws = conj a * (a * kirillovInnerProduct D Ws Ws) := by ring
          _ = conj a * conj (Ws 1) := by rw [ha_def, div_mul_cancel₀ _ hkne]
          _ = conj (a * Ws 1) := by rw [map_mul]
    · rw [smul_smul, inv_mul_cancel₀ ha, one_smul]

theorem ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.mirabolicAverageOfNormalisation_holds : ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.MirabolicAverageOfNormalisation := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.MirabolicAverageOfNormalisation ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.MirabolicAverageSpecial
  intro hSp x D r' V₀ P0 ψ0 hPc μ0 hH σ hgen W hW
  have hPc' := hPc
  obtain ⟨hcpt, hO, hV0, hdec, hψc, hmul, hn, hU, hκ, hsupp⟩ := hPc
  set Wo := ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.characterAverageSubgroup μ0 ψ0 W with hWo
  have hmem : Wo ∈ σ.Wh D.ψ⁻¹ := mirabolicAverage_mem_whittaker_inv D hW P0 hcpt ψ0 hψc hn μ0 hH
  have hright : ∀ g, ∀ p ∈ P0, Wo (g * p) = (ψ0 p)⁻¹ * Wo g := fun g p hp =>
    mirabolicAverage_whittaker_mul_right D hW P0 ψ0 hψc hmul hn μ0 hH g p hp
  by_cases h1 : Wo 1 = 0
  · left
    have hP : ∀ mm ∈ (ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.MirabolicSet (r' + 1) : Set (x.G (r' + 1))), Wo mm = 0 := fun mm hm => by
      by_contra hne
      obtain ⟨u, hu, p, hp, e⟩ := hsupp Wo (left_eq D hmem) hright mm hm hne
      have h2 := hright 1 p hp
      rw [one_mul] at h2
      apply hne
      rw [e, left_eq D hmem u hu p, h2, h1, mul_zero, mul_zero]
    exact kirillov_injective_inv_character D σ hgen Wo hmem fun g => by rw [ev_d1_eq_apply_Mb]; exact hP _ (Mb_zero_mem_Pr g)
  · right
    obtain ⟨c, hc0, hspec⟩ := hSp x D r' V₀ P0 ψ0 hPc' σ Wo hmem hright h1
    refine ⟨c⁻¹, c • Wo, ?_, hspec, ?_⟩
    · obtain ⟨Λ, v, hΛ, e⟩ := hmem
      refine ⟨c • Λ, v, fun u hu1 hu2 b => ?_, ?_⟩
      · simp only [LinearMap.smul_apply, smul_eq_mul, hΛ u hu1 hu2 b]; ring
      · rw [e]; funext g; simp
    · rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
