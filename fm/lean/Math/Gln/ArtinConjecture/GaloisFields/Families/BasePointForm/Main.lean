import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.Statement
import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.Character
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open ArtinGaloisProofs.TwistedFormsAreAnchors
open ArtinGalois.Fam.TwistedFormsAreAnchors (SatAll SqDet BlocksAtLimitPrimes CoefficientsContainHeckeEigenvalues N_join)

theorem ArtinGalois.Fam.TwistedFormsAreAnchors.n_join_holds : ArtinGalois.Fam.TwistedFormsAreAnchors.N_join := by
  unfold ArtinGalois.Fam.TwistedFormsAreAnchors.N_join
  intro hsatAll hblkR hoHasP
  unfold ArtinGalois.Fam.AnchorImplication
  intro _ hIns _hApiS h0 h8a _hdesc hform B D A η φ hOK hS0p hfin hPi
  have hs := hsatAll B D A η φ hIns hPi
  have hdE : A.IsDescE η D.K φ := descE A sqDet_holds hs hPi
  have hAri : A.Ari η := ArtinGaloisProofs.DescentMatchAlmostAll.arithmetic_of_isOfFinOrder A h0 hfin
  have hmid : A.Mid D.K := ArtinGaloisProofs.DescentMatchAlmostAll.mid A
  obtain ⟨-, htor, -, -, hinv, hf0⟩ := hform B D A η hAri hOK hS0p D.K hmid φ hdE
  obtain ⟨hc, hbel, -, -⟩ := id hPi
  refine ⟨hdE, hs, fun j hj => ?_⟩
  let χ := mkChi A hAri.1 hfin j hj
  have hδ : χ.δ = 1 := rfl
  have hF0 : IsForm 0 χ φ := form0 χ hmid.1.1 hδ (hf0 j (toDatumWithoutLimitPrimes χ hmid.1.1) hj rfl)
  have hblk := hblkR B D A η φ χ hIns hOK hS0p hfin hPi hδ
  refine ⟨χ, rfl, ⟨hinv A.gal, ⟨hF0, ?_⟩, ?_, hδ, ?_, htor⟩, ?_⟩
  · filter_upwards [hblk] with n hn
    exact isForm_of_isForm_zero_of_blocks χ hδ hF0 n hn
  · obtain ⟨m, hm, hη⟩ := hfin.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, MonoidHom.ext fun x => by
      change (η (j x)) ^ m = 1
      rw [← MonoidHom.pow_apply, hη]; rfl⟩
  ·
    let H : RamanujanSelberg.Pl D.K → (Ql B.p)[X] := fun w => if h : ∃ a, RamanujanSelberg.Sat w φ a then hp B h.choose else 0
    refine ⟨H, ?_, h8a B D A η hfin D.K hmid.1 H ?_⟩
    · filter_upwards [hbel.1] with w hw
      exact ⟨hw.choose, hw.choose_spec, dif_pos hw⟩
    · filter_upwards [hbel.1, eventually_p_notMem_asIdeal (D := D)] with w hw hpw P f hP hf
      change (if h : ∃ a, RamanujanSelberg.Sat w φ a then hp B h.choose else 0) = _
      rw [dif_pos hw]
      exact hs w P f _ hpw hP hf (satAt_of hc hbel.1 hw.choose_spec)
  · intro c hv hη1
    subst hη1
    exact hoHasP B D A φ c χ hIns hOK hS0p hPi hv
      (MonoidHom.one_comp j) hδ hs
