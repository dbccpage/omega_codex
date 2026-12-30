import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedInduction.SphericalScaling
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix
noncomputable section
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph ArtinGaloisProofs.UnramifiedSphericalVector

theorem ArtinGalois.AutomorphicHeckeAnalysis.URep2.uSphI_holds : ArtinGalois.AutomorphicHeckeAnalysis.URep2.PrincipalSeriesSphericalVector := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.URep2.PrincipalSeriesSphericalVector
  intro k _ _ w N _ e he χ hχ E hE
  have he0 : ∀ i, e i ≠ 0 := fun i h => by
    have := he i
    rw [h, norm_zero] at this
    exact zero_ne_one this
  choose c hc hcc using hχ
  choose a ha using fun i => irr_ne (χ i)
  have hv0 : PiTensorProduct.tprod ℂ a ≠ 0 := tprod_ne a ha
  have hRK : ∀ g, ∀ κ ∈ IntegralGLSubgroup w (Fin N), iwasawaSphericalFunction (v := w) e (g * κ) = iwasawaSphericalFunction (v := w) e g :=
    fun g κ hκ => (isPhi_iwasawaSphericalFunction e).right κ hκ g
  refine ⟨fun g => iwasawaSphericalFunction (v := w) e g • PiTensorProduct.tprod ℂ a, ?_, ?_, ?_, ?_⟩
  · unfold LocalCorrespondence.Ind
    refine ⟨open_fix (fun g => iwasawaSphericalFunction (v := w) e g • PiTensorProduct.tprod ℂ a) (IntegralGLSubgroup w (Fin N)) integralGLSubgroup_open
      fun g κ hκ => by rw [hRK g κ hκ], ?_⟩
    intro p l g hp hl
    have hup : Up (v := w) p := fun a b hab => hp (by show (E.symm b).1 < (E.symm a).1; rw [E_fst E hE, E_fst E hE]; exact hab)
    have hpl : ∀ i, p.val i i = (l i).val 0 0 := fun i => by
      have := hl i 0 0
      rwa [E_mk E hE] at this
    have ht : ∀ i, ((GeneralLinearGroup.det (l i) : (w.adicCompletion k)ˣ) : w.adicCompletion k) = p.val i i :=
      fun i => by simp [hpl]
    beta_reduce
    rw [iwasawaSphericalFunction_upper_mul he0 hup, map_smul, map_tprod_cc χ c hcc l a, smul_smul, smul_smul,
      scal w c hc hup _ ht]
    congr 1
    simp only [Pi.zero_apply, zero_add, Nat.cast_one, expo, GeneralLinearGroup.val_det_apply]
    ring
  · intro h
    have := congrFun h 1
    simp only [iwasawaSphericalFunction_of_integral (one_mem (IntegralGLSubgroup w (Fin N))), one_smul, Pi.zero_apply] at this
    exact hv0 this
  · intro h hh
    funext g
    beta_reduce
    rw [hRK g h (by rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hh)]
  · intro Λ g y
    exact hk_eq w he0 _ Λ g y
