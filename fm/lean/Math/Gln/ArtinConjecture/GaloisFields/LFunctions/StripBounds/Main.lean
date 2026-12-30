import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.BoundednessTempered
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.CharacterBounds
import Gln.ArtinConjecture.GaloisFields.LFunctions.StripBounds.ExponentialSum
import Gln.ArtinConjecture.GaloisFields.LFunctions.StripBounds.SeriesBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.StripBounds.RankinSelbergGrowth
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
noncomputable section

theorem ArtinGalois.InducedOftenGood.boundednessOfTempered_holds : ArtinGalois.InducedOftenGood.BoundednessOfTempered := by
  unfold ArtinGalois.InducedOftenGood.BoundednessOfTempered
  intro hSubgroupTreeOfCharts hMain hGW hMS hCT hE2 hA12 htemperedMember hRS hMatch
  unfold ArtinGalois.InducedOftenGood.EulerProductBound
  intro k k' L K _ _ _ _ hS T Tw hBF hd
  obtain ⟨a, ε, r, hL⟩ := hMain.llc.2.2.1
  obtain ⟨e₁, he⟩ := hMatch hSubgroupTreeOfCharts hMain hGW hMS hCT hE2 hA12 k k' L K hS T Tw hBF hd a ε r hL
  obtain ⟨ϑ, hϑ, hB⟩ := hMain.lrs K T.B T.sph
  have hBd : ArtinGalois.Pair.Bd ϑ T.φd := by
    unfold ArtinGalois.TwistedNonvanishingTowers₂.Twist.φd
    let _ := ArtinGalois.alg (hS.le1.trans hS.le2)
    exact ArtinGaloisProofs.e_core.ind_Bd hB
  obtain ⟨C, hC⟩ := hBd
  have hC' : ∀ w m, 0 < m → ‖T.φd w m‖ ≤ max C 0 * RamanujanSelberg.q w ^ ((1 / 2 - ϑ) * (m : ℝ)) := fun w m hm =>
    (hC w m hm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (ArtinGaloisProofs.e_adj.qpos w).le _))
  obtain ⟨A, hA⟩ := ArtinGaloisProofs.StripExponentialBound.twistedPartialEulerProduct_bd Tw.toTower T.Sig T.φd Tw.N hϑ (le_max_right C 0) hC'
  refine ⟨A, e₁, fun e he' t ht G hG hGL => ⟨?_, ?_⟩⟩
  · have htemp := htemperedMember k Tw e t ht.1
    obtain ⟨f, hf⟩ := ht.1
    have hcard : ∀ w, (t w).card = Tw.N := fun w => (hf.2.2.1 w).1.trans hf.1.1
    exact ArtinGaloisProofs.StripExponentialBound.bound_closure hG.continuous fun u hu => by
      rw [hGL u hu]; exact hA t htemp hcard u hu.le
  · obtain ⟨SK, m, c, g, η, SKp, -, hfg, Φ, hΦ, hM⟩ := he e he' t ht
    intro a b
    exact ArtinGaloisProofs.StripExponentialBound.growth_of_match hRS hL (fun i => SK.f (c i)) g η
      (fun i => ⟨(hfg i).1, (hfg i).2.1, (hfg i).2.2.2⟩) SKp Φ hΦ G _ hG hGL hM a b
