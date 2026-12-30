import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryPlaces.BlockCondition
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SelectedPartAuxiliaryPlace
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {n : ℕ} {i : Fin D.r} {w : RamanujanSelberg.Pl D.K}

theorem q_near (hC : LocalCorrespondence.LLC) (hn : n ≠ 0) (hv : PlaceLiesAbove w (D.q i n)) :
    ‖B.iC.symm ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) - 1‖ < 1 := by
  obtain ⟨e, he, -, -, -⟩ := ArtinGaloisProofs.F8_blocks.ext_data hC hv
  have hq : Ideal.absNorm (D.q i n).asIdeal = Ideal.absNorm w.asIdeal :=
    ArtinGaloisProofs.a5_l5s.q_eq e (ArtinGaloisProofs.F8_blocks.deg_one hv e he)
  have h1 := D.qnorm i n
  rw [hq] at h1
  have h2 : ((B.p : ℕ) : ℤ) ∣ ((Ideal.absNorm w.asIdeal : ℕ) : ℤ) - 1 := by
    refine dvd_trans (Int.natCast_dvd_natCast.2 (dvd_pow_self B.p hn)) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_)
    push_cast
    rw [h1, sub_self]
  obtain ⟨m, hm⟩ := h2
  have h3 : ((Ideal.absNorm w.asIdeal : ℕ) : Ql B.p) - 1 = (B.p : Ql B.p) * (m : Ql B.p) := by
    have := congrArg (Int.cast : ℤ → Ql B.p) hm
    push_cast at this
    exact this
  rw [map_natCast, h3, norm_mul]
  refine mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ?_ (IsUltrametricDist.norm_intCast_le_one (Ql B.p) m)
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), norm_algebraMap']
  exact Padic.norm_p_lt_one

end ArtinGaloisProofs.SelectedPartAuxiliaryPlace

open ArtinGaloisProofs.SelectedPartAuxiliaryPlace in
set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.twoBlockLocalLineOrZero_holds : ArtinGalois.Fam.TwoBlockLocalLineOrZero := by
  unfold ArtinGalois.Fam.TwoBlockLocalLineOrZero
  intro h43 hgen hgt hS hC hK B D c _ _ n χ f φ hfin _ _ hcusp hsph hE
  obtain ⟨c0, hc0⟩ := ArtinGaloisProofs.NebentypusLocalLevels.invNebentypusAtPoint_hom hfin hE
  refine ⟨c0, fun cc hcc w i hn hv σ hσ Uw hU emb hemb P M tP tM hP hM => ?_⟩
  obtain ⟨h1cc, hm⟩ := hc0 cc hcc
  have hu : ∀ e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q i n)) (LocalCorrespondence.lf w.1), e.Over → e.f (D.unif i n) = emb (D.unif i n) := fun e he =>
    ((ArtinGalois.Fam.eUnif_holds B D i n w.1 hv).2 e.f emb (fun x => he x) hemb).2
  obtain ⟨e0, he0, -, -, hnorm⟩ := ArtinGaloisProofs.F8_blocks.ext_data hC hv
  have hvE : Valued.v (emb (D.unif i n)) = WithZero.exp (-1 : ℤ) := by
    rw [← hu e0 he0]
    have hnu := SymplecticTransfer.norm_of_val _ (D.hunif i n)
    have hqq : SymplecticTransfer.qv (D.q i n) = SymplecticTransfer.qv w.1 :=
      congrArg (fun q : ℕ => (q : ℝ)) (ArtinGaloisProofs.a5_l5s.q_eq e0 (ArtinGaloisProofs.F8_blocks.deg_one hv e0 he0))
    have h0 : e0.f (D.unif i n) ≠ 0 := fun h => by
      have h' : Valued.v (D.unif i n) = 0 := by rw [e0.f.injective (h.trans (map_zero e0.f).symm)]; exact map_zero _
      exact WithZero.exp_ne_zero ((D.hunif i n).symm.trans h')
    obtain ⟨k, hk, hkn⟩ := ArtinGaloisProofs.F8_blocks.v_exp h0
    rw [hnorm] at hkn
    have hk1 : k = -1 := by
      refine (zpow_right_inj₀ (by linarith [SymplecticTransfer.one_lt_residueCard₇ w.1]) (SymplecticTransfer.one_lt_residueCard₇ w.1).ne').1 ?_
      rw [← hkn, ← hqq]; exact hnu
    rw [← hk1]; exact hk
  have hne : emb (D.unif i n) ≠ 0 := fun h => WithZero.exp_ne_zero (hvE.symm.trans (by rw [h]; exact map_zero _))
  obtain ⟨π, hπe⟩ : ∃ π : (w.1.adicCompletion D.K)ˣ, (π : w.1.adicCompletion D.K) = emb (D.unif i n) :=
    ⟨Units.mk0 _ hne, rfl⟩
  rw [← hπe] at hvE hP hM
  obtain ⟨σ', e, he, h1, h2⟩ := frame_ex hv σ
  have hσg : σ.Generic := hgen _ _ φ w.1 σ hcusp hσ
  have hσ'g : σ'.Generic := by
    by_cases ho : PlaceLiesAbove w.1 (D.qt i n)
    · rw [h1 ho]; exact hσg
    · exact hgt _ _ _ _ (h2 ho) hσg
  have hN : D.N = 2 * B.b + 1 := B.hp
  have hq := q_near (D := D) hC hn hv
  have hcu : ArtinGalois.Fam.IsAlmostSphericalCuspForm φ := ⟨hcusp, hsph⟩
  have hiff := c3_iff hv hvE hC hS hK hE hcu hσ h1 h2 (fun e he => (hu e he).trans hπe.symm)
  obtain ⟨hX, hj⟩ := local_X hE h1cc hm hn hv hvE σ σ' e he Uw hU P M tP tM hP hM (Ideal.absNorm w.1.asIdeal)
  have loc := fun (ar : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) (Φ : (LocalCorrespondence.lf w.1).W)
      (hΦ : ((ar (LocalCorrespondence.lf w.1) Φ : (LocalCorrespondence.lf w.1).Kˣ) : (LocalCorrespondence.lf w.1).K) = (π : w.1.adicCompletion D.K)) =>
    local43 h43 (ArtinGaloisProofs.F8_blocks.p_ne_two (B := B)) B.iC hL hN σ' hσ'g (Ideal.absNorm w.1.asIdeal) rfl hq π
      (residualNebentypusCharacter f hv hvE) (residualNebentypusCharacter_isChi hv hvE) Φ hΦ
  intro X
  have hX' : X = (Cut B.iC (Ideal.absNorm w.1.asIdeal) B.b (EigenspaceHeckeOperator σ' (B.b + 1) (residualNebentypusCharacter_isChi (f := f) hv hvE) le_rfl)).map
      (eigenspaceToFixedVectors hv hvE σ σ' e Uw) := hX
  rw [hX']
  constructor
  · intro hB
    obtain ⟨ar, ε, r, hL⟩ := hC.2.2.1
    obtain ⟨Φ, hΦ, hart⟩ := ArtinGaloisProofs.F8_blocks.ex_unif hC hL.1 hv
    have hart' := (hart e0 he0).trans ((hu e0 he0).trans hπe.symm)
    have h := (loc ar ε r hL Φ hart').1 (hiff.1 hB ar ε r hL Φ hΦ hart')
    exact (Submodule.equivMapOfInjective _ hj _).finrank_eq.symm.trans h
  · intro hB
    rw [hiff] at hB
    push_neg at hB
    obtain ⟨ar, ε, r, hL, Φ, hΦ, hart, hc3⟩ := hB
    rw [(loc ar ε r hL Φ hart).2 hc3, Submodule.map_bot]
