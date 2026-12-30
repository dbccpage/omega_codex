import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.WeilGroupImage
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.FiniteOrderPeriods
set_option autoImplicit false
open NumberField
noncomputable section

theorem ArtinGalois.Fam.F8B_hk3.wDl_holds : ArtinGalois.Fam.F8B_hk3.WDl := by
  unfold ArtinGalois.Fam.F8B_hk3.WDl
  intro p _ ι K _ ρ v i V _ _ hov hN hV hp
  obtain ⟨Φ, t, hΦ, hadd, hcont, hne⟩ := ArtinGaloisProofs.F8k_wd.phi_t p K v hp
  refine ⟨Φ, t, 1, 1, hΦ, hadd, hcont, hne, by simp, fun _ => Commute.one_left _, Commute.one_left _, ?_⟩
  intro m a g _ himg
  have hg := ArtinGaloisProofs.F8k_wd.gal_of_img hov himg
  have e := hV _ g hg himg
  rw [hN, smul_zero, IsNilpotent.exp_zero]
  ext r s
  rw [Subsingleton.elim r 0, Subsingleton.elim s 0]
  simp only [LocalCorrespondence.LF.nrm]
  simp
  rw [← map_mul]
  exact e.symm

theorem ArtinGalois.Fam.F8B_hk3.wDp_holds : ArtinGalois.Fam.F8B_hk3.WDp := by
  unfold ArtinGalois.Fam.F8B_hk3.WDp
  intro p _ ι K _ ρ v i V hρ hfin _ hN hV _
  obtain ⟨m, hm, hf⟩ := hfin
  intro j P hS
  have hR := ArtinGaloisProofs.F8k_wd.isLocalRep_pullback hS.1 hρ
  have hf' : ∀ g ∈ DworkFamily.St.localGaloisSubgroup j K P, DworkFamily.St.pullbackToLocalGalois j ρ g ^ m = 1 := fun g hg => hf _ hg.2
  refine ⟨fun γ => (DworkFamily.St.pullbackToLocalGalois j ρ γ).val, 0,
    LocalCoefficients.Gal.IsPotCrystallineWeilAction.isWD_of_character (ArtinGaloisProofs.F8k_wd.wp_fin hR hm hf') hR (fun _ _ => rfl) (fun _ _ _ _ _ => rfl), ?_,
    fun _ => ⟨1, 1, by simp, fun _ => Commute.one_left _, Commute.one_left _, ?_, ?_⟩⟩
  · intro γ hγ w himg
    have e := hV w _ hγ.2 himg
    simp only [LocalCorrespondence.WD.tr, Matrix.trace_fin_one, LocalCorrespondence.LF.nrm, mul_zero, Complex.cpow_zero, one_mul]
    exact e.symm
  · rw [hN]
    simp
  · intro γ hγ w himg
    have e := hV w _ hγ.2 himg
    ext r s
    rw [Subsingleton.elim r 0, Subsingleton.elim s 0]
    simp only [LocalCorrespondence.LF.nrm]
    simp
    exact e.symm
