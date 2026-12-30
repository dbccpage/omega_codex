import Gln.ArtinConjecture.GaloisFields.Families.DatumExistence.ConclusionStatement
import Gln.ArtinConjecture.GaloisFields.Families.DatumExistence.FiniteDimension
import Gln.ArtinConjecture.GaloisFields.Families.DatumExistence.ComplexConjugation
set_option autoImplicit false
open NumberField
open scoped Pointwise
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep IsRep localGaloisSubgroup pullbackToLocalGalois IsCrystallineRep HasHodgeTateWeightMultiset cyc)
open ArtinGalois.Data (LieOverSamePlace Over TotReal Cosets stepWeights)
open ArtinGalois.Fam (Base Datum Lies NatHyperfilter₂ BaseOf DatumOf F0 ArisesFromData)
noncomputable section

theorem ArtinGalois.Fam.F0_join.n_join_holds : ArtinGalois.Fam.F0_join.N_join := by
  unfold ArtinGalois.Fam.F0_join.N_join
  intro hD hG hP hO h6 h7 h9 h11 hAx hMu
  have H : ArtinGalois.Fam.F0_join.Hyp := ⟨h6, h7, h9, h11, hAx, hMu⟩
  unfold ArtinGalois.Fam.F0_join
  intro B d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 hB
  refine ⟨hD H B d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 hB, ?_⟩
  intro D hDat
  obtain ⟨gal, cop, finiteDimensional_Mt, onto, real, unr, spl, small, ωR⟩ := hG H B d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 hB D hDat
  obtain ⟨rep, prop, unrψ, anti, crys, ht, t, cos, dist⟩ := hP H B d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 hB D hDat
  obtain ⟨o1, o2, o3, o4, o5⟩ := hO H B d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 hB D hDat
  obtain ⟨hGr, -, hkk, hfv, hU, -⟩ := hDat
  obtain ⟨hb, hκ, -, hj, hE⟩ := hB
  have hkpF : d2.kp ≤ D.F := le_trans (ArtinGaloisProofs.F0_join.kPlus_le_F_signCharacter d9) (ArtinGaloisProofs.F0_join.ground_le hGr)
  have hEk : d2.E ≤ d2.k := by
    unfold ArtinGalois.Data.I2.k; exact le_sup_left.trans le_sup_left
  have hkkk : d2.k ≤ d7.kk := by
    unfold ArtinGalois.Data.I7.kk; exact le_sup_left
  have hkF : D.kk ≤ D.kF := D.hkk
  have hfvkk : LieOverSamePlace D.kk d8.Pv d7.fv := by rw [hkk]; exact d8.hPv.2.1
  have hc6 := h6 B.p d1 d2 d3 d4 d5 d6
  haveI : FiniteDimensional ℚ d6.M := ArtinGaloisProofs.F0_join.fd_M d6 hc6
  haveI : FiniteDimensional ℚ (D.kF ⊔ (D.F ⊔ d6.M) : Fld) := by
    unfold ArtinGalois.Fam.Datum.kF; infer_instance
  obtain ⟨c0, hc0⟩ := ArtinGaloisProofs.F0_join.exists_cc
  obtain ⟨dW, a, isW⟩ := hAx B.p (D.kF ⊔ (D.F ⊔ d6.M)) d7.frakKCompositumM c0 d8.Pv inferInstance d8.hPv.1
  let A : F0 D :=
    { usesPlaceSet := hU
      gal := gal
      cop := cop
      ω := d2.ω
      ωpm := ArtinGaloisProofs.F0_join.omega_eq_one_or_neg_one
      ωmul := fun x _ y _ => ArtinGaloisProofs.F0_join.ω_mul x y
      cc := d6.c
      cocyc := ArtinGaloisProofs.F0_join.cocyc_sup hkpF
      M := D.F ⊔ d6.M
      Mt := D.F ⊔ d6.Mt
      finiteDimensional_Mt := finiteDimensional_Mt
      hM := ArtinGaloisProofs.F0_join.mem_gal_sup_iff_cocycle_eq_zero hkpF
      hMt := ArtinGaloisProofs.F0_join.hMt_sup hkpF
      onto := onto
      real := real
      unr := unr
      spl := spl
      hE := by rw [hE, hkk]; exact hEk.trans hkkk
      vp := by
        intro P P0 hP hP0
        have h1 : LieOverSamePlace D.kk P d7.fv := Eq.trans hP.2 hfv.2.symm
        rw [hkk] at h1
        have h2 : LieOverSamePlace d2.E P d7.fv := ArtinGaloisProofs.F0_join.samePl_mono (hEk.trans hkkk) h1
        have h3 : LieOverSamePlace d2.E d7.fv d3.v0 := ArtinGaloisProofs.F0_join.samePl_mono hEk d7.hfv.2
        have h5 : P0 = d3.P := Ideal.ext fun x => (hP0 x).trans (by rw [hj]; exact (d3.hP x).symm)
        rw [hE, h5]
        exact Eq.trans h2 (Eq.trans h3 d3.e0)
      t := t
      cos := cos
      ψ := d8.ψ
      rep := rep
      prop := prop
      unrψ := unrψ
      anti := anti
      crys := crys
      w := d8.w
      ht := ht
      dist := dist
      Gv := d7.frakKCompositumM
      hGv := by
        refine ⟨by rw [hkk]; unfold ArtinGalois.Data.I7.frakKCompositumM; exact le_sup_left, ?_⟩
        unfold ArtinGalois.Data.I7.frakKCompositumM
        refine sup_le ?_ ?_
        · rw [← hkk]; exact hkF.trans le_sup_left
        · exact (le_sup_right : d6.M ≤ D.F ⊔ d6.M).trans le_sup_right
      Pv := d8.Pv
      hPv := ⟨d8.hPv.1.1, Eq.trans hfvkk hfv.2⟩
      small := small
      least := by
        intro σ P hσ hP
        rw [hb, hκ]; exact d8.hPv.2.2 σ P hσ hP
      ωR := ωR
      c0 := c0
      hc0 := hc0
      dW := dW
      a := a
      isW := isW }
  exact ⟨A, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨o1, o2, o3, o4, o5⟩⟩
