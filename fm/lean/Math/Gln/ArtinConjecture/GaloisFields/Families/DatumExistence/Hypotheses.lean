import Gln.ArtinConjecture.GaloisFields.Families.DatumGalois.Main
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.AuxiliaryPrimes
set_option autoImplicit false
open scoped Classical Pointwise NumberField
open DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over Cosets stepWeights I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum ReflectionTowerDatum Ground CycExt Kf sqrtF TotReal)
noncomputable section
namespace ArtinGaloisProofs.F0_final

def DatumExistenceHypotheses : Prop := ArtinGalois.BNodes2.DihedralStepTotallyRealClaims ∧ ArtinGalois.BNodes2.TwoStepTowerUnramifiedClaims ∧ ArtinGalois.BNodes6.I9Onto ∧ ArtinGalois.AutomorphyLiftingGlobalData.LimitPrimeGoodness ∧ ArtinGalois.Fam.AxisGen ∧
  ArtinGalois.Fam.MuInf

variable {B : ArtinGalois.Fam.Base} {d1 : I1} {d2 : I2 d1} {d3 : I3 B.p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
  {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9} {d11 : ReflectionTowerDatum d10}

section gal
open ArtinGaloisProofs.F0K_gal

theorem core2 (hyp : ArtinGaloisProofs.F0_final.DatumExistenceHypotheses) {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) {σ : AbsGaloisRat}
    (hσ : σ ∈ Gal d2.kp) : ∃ h ∈ Gal D.K, σ⁻¹ * h ∈ Gal d6.Mt := by
  obtain ⟨g, hg, gL, gk, gc, gM⟩ := hyp.2.2.1 B.p d1 d2 d3 d4 d5 d6 d7 d8 d9 1 (one_mem _) 1 1 (one_mem _) σ hσ
  have := ArtinGaloisProofs.F0K_psi.finiteDimensional_K_sup_Mt (d6 := d6) d9
  obtain ⟨h, hh, e⟩ := ArtinGaloisProofs.b1_omega.surj d10.hΩ.1 (ArtinGaloisProofs.F0K_psi.stable_K_sup_Mt d9) d10.hΩ.2.2.2.2.1 g hg
  have hFD := ArtinGaloisProofs.F0K_psi.F_le_and_le_omega hD
  have hKsub : d9.K ≤ d9.K ⊔ d6.Mt := le_sup_left
  have Lle : d1.L ≤ d9.K := by unfold I9.K Kf; exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have kle : d2.k ≤ d9.K := by unfold I9.K Kf; exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have cle : cyc B.p ≤ d9.K := by unfold I9.K Kf; exact le_sup_right
  have hK : h ∈ Gal D.K := by
    rw [hD.2.1]
    unfold Kf
    refine ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨?_, ?_⟩,
      RegularReciprocity.PadicHodgeComparison.gal_anti hFD.2 hh⟩, ?_⟩
    · exact RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun x hx => by rw [← e x (hKsub (Lle hx)), gL x hx, AlgEquiv.one_apply]
    · exact RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun x hx => by rw [← e x (hKsub (kle hx)), gk x hx, AlgEquiv.one_apply]
    · exact RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun x hx => by rw [← e x (hKsub (cle hx)), gc x hx, AlgEquiv.one_apply]
  have hσM : ∀ x ∈ d6.Mt, h x = σ x := fun x hx => by
    rw [← e x (le_sup_right (a := d9.K) hx)]; exact gM x hx
  refine ⟨h, hK, RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun x hx => ?_⟩
  rw [AlgEquiv.mul_apply, hσM x hx, ArtinGaloisProofs.F0K_psi.inv_app]

theorem exists_mem_gal_cocycle_eq_and_sign_eq (hyp : ArtinGaloisProofs.F0_final.DatumExistenceHypotheses) {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) (a : ZMod B.p) (e : ℤ)
    (he : e = 1 ∨ e = -1) : ∃ g ∈ Gal D.K, d6.c g = a ∧ d2.ω g = e := by
  obtain ⟨σ, hσ, hca, hωa⟩ := d6.onto a e he
  obtain ⟨h, hK, hk⟩ := core2 hyp hD hσ
  obtain ⟨hkp, hc0, hw0⟩ := (d6.hMt _).1 hk
  have eh : h = σ * (σ⁻¹ * h) := by group
  refine ⟨h, hK, ?_, ?_⟩
  · rw [eh, d6.cocyc σ hσ _ hkp, hc0, mul_zero, add_zero, hca]
  · have hs : h (ArtinGalois.Data.sq (d2.l1 : ℚ)) = σ (ArtinGalois.Data.sq (d2.l1 : ℚ)) :=
      ArtinGaloisProofs.F0K_psi.app_of_inv σ h _ (ArtinGaloisProofs.F0K_psi.omega_eq_one_iff_apply_sqrt.1 hw0)
    rw [← hωa]
    simp only [I2.ω, ArtinGalois.Data.quad, hs]

theorem totReal2 (hyp : ArtinGaloisProofs.F0_final.DatumExistenceHypotheses) {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) :
    TotReal (D.F ⊔ d6.Mt) :=
  ArtinGaloisProofs.b1_omega.TotReal_sup (fun c hc x hx => d10.hΩ.2.2.1 c hc x ((ArtinGaloisProofs.F0K_psi.F_le_and_le_omega hD).2 hx))
    (hyp.1 B.p d1 d2 d3 d4 d5 d6).2.2

theorem small2 (hyp : ArtinGaloisProofs.F0_final.DatumExistenceHypotheses) {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) (P : Ideal Zb)
    (hP : ArtinGalois.Fam.Lies P D.vv) : ∃ P' : Ideal Zb, P'.IsMaximal ∧ LieOverSamePlace D.kF P P' ∧ LieOverSamePlace d7.frakKCompositumM P' d8.Pv ∧
    ∀ P'' : Ideal Zb, P''.IsMaximal → LieOverSamePlace D.kF P P'' → LieOverSamePlace d7.frakKCompositumM P'' d8.Pv →
      LieOverSamePlace (D.kF ⊔ (D.F ⊔ d6.M)) P' P'' := by
  have hkk : d7.kk ≤ D.kF := ArtinGaloisProofs.F0K_psi.kk_le_kF₂ hD
  have hkF : D.kF ≤ D.K := sup_le D.hEK D.hFK
  have fdkF : FiniteDimensional ℚ D.kF := by unfold ArtinGalois.Fam.Datum.kF; infer_instance
  have fdkM : FiniteDimensional ℚ d7.frakKCompositumM := by
    have := ArtinGaloisProofs.F0K_psi.finiteDimensional_kF_sup_F_sup_M D d6
    exact ArtinGaloisProofs.b1_omega.fd_of_le (ArtinGaloisProofs.F0K_psi.kM_le_kF_sup hD)
  have hkp : d2.kp ≤ d7.kk := (d7.st2.1.1.trans le_sup_left).trans le_sup_right
  have hsame : LieOverSamePlace d7.kk P d8.Pv := by
    have h2 : LieOverSamePlace D.kk P d7.fv := hP.2.trans hD.2.2.2.1.2.symm
    rw [hD.2.2.1] at h2
    exact Eq.trans h2 (Eq.symm d8.hPv.2.1)
  have := hP.1.isPrime
  have := d8.hPv.1.1.isPrime
  have fdkk : FiniteDimensional ℚ d7.kk := ArtinGaloisProofs.b1_omega.fd_of_le hkk
  obtain ⟨τ, hτ, hτP⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.trans_F d7.kk P d8.Pv hsame
  have hτp : τ ∈ Gal d2.kp := RegularReciprocity.PadicHodgeComparison.gal_anti hkp hτ
  obtain ⟨g, hgK, hgM⟩ := core2 hyp hD hτp
  have hgkk : g ∈ Gal d7.kk := RegularReciprocity.PadicHodgeComparison.gal_anti (hkk.trans hkF) hgK
  have stM := ArtinGaloisProofs.F0K_psi.stable_Mt d6 (le_refl d2.kp)
  have hu : g * τ⁻¹ ∈ Gal d7.frakKCompositumM := by
    refine RegularReciprocity.PadicHodgeComparison.gal_anti (sup_le_sup_left field_le_overfield_smallPlace _) (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨mul_mem hgkk (inv_mem hτ), ?_⟩)
    refine RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun y hy => ?_
    have hy' : τ⁻¹ y ∈ d6.Mt := stM τ⁻¹ (inv_mem hτp) y hy
    rw [AlgEquiv.mul_apply, ArtinGaloisProofs.F0K_psi.app_of_inv τ g _ (RegularReciprocity.PadicHodgeComparison.mem_gal.1 hgM _ hy')]
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hP'eq : g • P = (g * τ⁻¹) • d8.Pv := by rw [hτP, mul_smul, inv_smul_smul]
  have hmax : (g • P).IsMaximal := max_smul hP.1 g
  have hs1 : LieOverSamePlace D.kF P (g • P) := Eq.symm (ArtinGaloisProofs.InducedHodgeTateWeightStep.same_smul (RegularReciprocity.PadicHodgeComparison.gal_anti hkF hgK) P)
  have hs2 : LieOverSamePlace d7.frakKCompositumM (g • P) d8.Pv := by rw [hP'eq]; exact ArtinGaloisProofs.InducedHodgeTateWeightStep.same_smul hu _
  refine ⟨g • P, hmax, hs1, hs2, fun P'' hP'' h1 h2 => ?_⟩
  have := hmax.isPrime
  have := hP''.isPrime
  obtain ⟨σ, hσ, hσP⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.trans_F D.kF (g • P) P'' (Eq.trans (Eq.symm hs1) h1)
  obtain ⟨h, hh, hhP⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.trans_F d7.frakKCompositumM (g • P) P'' (Eq.trans hs2 (Eq.symm h2))
  have hdec : h⁻¹ * σ ∈ DecompositionGroupAt (g • P) := by
    show (h⁻¹ * σ) • (g • P) = g • P
    rw [mul_smul, ← hσP, hhP, inv_smul_smul]
  have hkkM : d7.kk ≤ d7.frakKCompositumM := le_sup_left
  have hukp : h⁻¹ * σ ∈ Gal d2.kp := RegularReciprocity.PadicHodgeComparison.gal_anti hkp
    (mul_mem (inv_mem (RegularReciprocity.PadicHodgeComparison.gal_anti hkkM hh)) (RegularReciprocity.PadicHodgeComparison.gal_anti hkk hσ))
  have hover : Over B.p (g • P) := ⟨hmax, nat_mem hs1 B.p (p_mem hP)⟩
  have hfixMt := (hyp.1 B.p d1 d2 d3 d4 d5 d6).2.1 (g • P) hover (h⁻¹ * σ) (Subgroup.mem_inf.2 ⟨hdec, hukp⟩)
  have hσM : σ ∈ Gal d6.M := RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun x hx => by
    have e1 : (h⁻¹ * σ) x = x := hfixMt x (field_le_overfield_smallPlace hx)
    have e2 : σ x = h x := ArtinGaloisProofs.F0K_psi.app_of_inv h σ x e1
    rw [e2, RegularReciprocity.PadicHodgeComparison.mem_gal.1 hh x (le_sup_right (a := d7.kk) hx)]
  have hFkF : D.F ≤ D.kF := le_sup_right
  have hσX : σ ∈ Gal (D.kF ⊔ (D.F ⊔ d6.M)) :=
    ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨hσ, ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨RegularReciprocity.PadicHodgeComparison.gal_anti hFkF hσ, hσM⟩⟩
  rw [hσP]
  exact Eq.symm (ArtinGaloisProofs.InducedHodgeTateWeightStep.same_smul hσX _)

theorem eventually_omega_frob_eq_neg_one (hyp : ArtinGaloisProofs.F0_final.DatumExistenceHypotheses) {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) :
    ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ∀ i P f, ArtinGalois.Fam.Lies P (D.q i n) → IsFrob D.F P f → d2.ω f = -1 := by
  obtain ⟨gg, hgs, hev⟩ := hD.2.2.2.2.2.2.2.2
  have hFD := ArtinGaloisProofs.F0K_psi.F_le_and_le_omega hD
  have fdF : FiniteDimensional ℚ D.F := inferInstance
  have fd9 : FiniteDimensional ℚ d9.F := (ArtinGaloisProofs.b1_omega.F_facts d9).1
  have cl := hyp.2.2.2.1 B.p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11
  have hn0 : ∀ i, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ h ∈ DecompositionGroupAt (d11.q (gg i) n) ⊓ Gal d9.F, ∀ σ ∈ Gal d9.F, ∀ x ∈ D.F,
      h (σ x) = σ x := fun i => (cl (gg i) (hgs i)).2.2 D.F hD.1 fdF
  choose n0 hn0 using hn0
  have hev2 : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ∀ i, n0 i ≤ n := by
    rw [Filter.eventually_all]
    intro i
    refine Filter.Eventually.filter_mono Filter.hyperfilter_le_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop _
  filter_upwards [hev, hev2] with n hn hn2
  intro i P f hP hf
  obtain ⟨σ, hσ, rfl⟩ := hn.1 i P hP
  set Q := d11.q (gg i) n with hQ
  have hQm : Q.IsMaximal := (d11.frob (gg i) (hgs i) n).1
  have hmax : (σ • Q).IsMaximal := max_smul hQm σ
  have hdec : DecompositionGroupAt (σ • Q) ⊓ Gal d9.F ≤ Gal D.F := by
    intro h hh
    rw [Subgroup.mem_inf] at hh
    have hu : σ⁻¹ * h * σ ∈ DecompositionGroupAt Q ⊓ Gal d9.F := by
      refine Subgroup.mem_inf.2 ⟨?_, mul_mem (mul_mem (inv_mem hσ) hh.2) hσ⟩
      show (σ⁻¹ * h * σ) • Q = Q
      have e : h • σ • Q = σ • Q := hh.1
      rw [mul_smul, mul_smul, e, inv_smul_smul]
    refine RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun x hx => ?_
    have e := hn0 i n (hn2 i) _ hu σ⁻¹ (inv_mem hσ) x hx
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, app_inv] at e
    have e2 := congrArg σ e
    rwa [app_inv, app_inv] at e2
  have qeq : qN D.F (σ • Q) = qN d9.F (σ • Q) := residueNorm_eq_of_dec_le hFD.1 hmax hdec
  have qeq2 : qN d9.F (σ • Q) = qN d9.F Q := by
    unfold qN; rw [show (σ • Q).under (𝓞 d9.F) = Q.under (𝓞 d9.F) from ArtinGaloisProofs.InducedHodgeTateWeightStep.same_smul hσ Q]
  have hf0 : IsFrob d9.F Q (σ⁻¹ * f * σ) := by
    refine ⟨mul_mem (mul_mem (inv_mem hσ) (RegularReciprocity.PadicHodgeComparison.gal_anti hFD.1 hf.1)) hσ, fun x => ?_⟩
    have h1 := hf.2 (σ • x)
    rw [qeq, qeq2] at h1
    have h2 := (Ideal.mem_pointwise_smul_iff_inv_smul_mem).1 h1
    rw [smul_sub, smul_pow', inv_smul_smul] at h2
    rwa [mul_smul, mul_smul]
  set s := ArtinGalois.Data.sq (d2.l1 : ℚ) with hs
  have hl1 : (d2.l1 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d2.prime.2.2.1.ne_zero
  have hsF : s ∈ d11.Fn n := d11.big n ((le_sup_of_le_left (le_sup_right (a := d9.K)) : sqrtF (d2.l1 : ℚ) ≤ _)
    (IntermediateField.subset_adjoin ℚ {s} rfl))
  have hfr := (d11.frob (gg i) (hgs i) n).2.2 _ hf0 s hsF
  have hg1 := ((d11.refl (gg i) (hgs i)).1).2.2
  have hgs' : gg i s = -s := by
    rcases ArtinGaloisProofs.InducedHodgeTateWeightStep.apply_sqrt_eq_or_eq_neg₂ (d2.l1 : ℚ) (gg i) with h | h
    · exfalso
      have := ArtinGaloisProofs.F0K_psi.omega_eq_one_iff_apply_sqrt.2 h
      rw [hg1] at this; norm_num at this
    · exact h
  rw [hgs'] at hfr
  have hf0s : (σ⁻¹ * f * σ) s = -s := by
    have e := app_inv (σ⁻¹ * f * σ) s
    rw [hfr, map_neg] at e
    exact neg_eq_iff_eq_neg.1 e
  have hne : (σ⁻¹ * f * σ) s ≠ s := by rw [hf0s]; exact (sq_ne_neg hl1).symm
  exact omega_eq_neg_one_of_apply_sqrt_ne ((fix_conj (ArtinGaloisProofs.InducedHodgeTateWeightStep.apply_sqrt_eq_or_eq_neg₂ (d2.l1 : ℚ)) σ f).not.1 hne)

theorem mu2 {D : ArtinGalois.Fam.Datum B} (hyp : ArtinGaloisProofs.F0_final.DatumExistenceHypotheses) (hD : ArtinGalois.Fam.DatumOf d11 D) :
    ∀ n, cyc (B.p ^ n) ≤ D.K ⊔ d10.Ω := by
  have hFD := ArtinGaloisProofs.F0K_psi.F_le_and_le_omega hD
  have h2p : 2 < B.p := by have := B.h7; omega
  have hcyc : cyc B.p ≤ D.K := by rw [hD.2.1]; unfold Kf; exact le_sup_right
  exact hyp.2.2.2.2.2 B.p D.F D.K d10.Ω h2p inferInstance hFD.2 hcyc
    (fun F1 h1 h2 h3 F2 h4 => (d10.hΩ.2.2.2.2.2 F1 (hFD.1.trans h1) h2 h3).1 F2 h4)

end gal

section psi
open RegularReciprocity.PadicHodgeComparison ArtinGaloisProofs.F0K_psi

theorem onto_K2 (hyp : ArtinGaloisProofs.F0_final.DatumExistenceHypotheses) {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) (a : ZMod B.p) :
    ∃ h ∈ Gal D.K, d6.c h = a ∧ d2.ω h = 1 := by
  obtain ⟨σ, hσ, hca, hωa⟩ := d6.onto a 1 (Or.inl rfl)
  obtain ⟨g, hg, gL, gk, gc, gM⟩ := hyp.2.2.1 B.p d1 d2 d3 d4 d5 d6 d7 d8 d9 1 (one_mem _) 1 1 (one_mem _) σ hσ
  have := finiteDimensional_K_sup_Mt (d6 := d6) d9
  obtain ⟨h, hh, e⟩ := ArtinGaloisProofs.b1_omega.surj d10.hΩ.1 (stable_K_sup_Mt d9) d10.hΩ.2.2.2.2.1 g hg
  have hFD := F_le_and_le_omega hD
  have hKsub : d9.K ≤ d9.K ⊔ d6.Mt := le_sup_left
  have Lle : d1.L ≤ d9.K := by unfold I9.K Kf; exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have kle : d2.k ≤ d9.K := by unfold I9.K Kf; exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have cle : cyc B.p ≤ d9.K := by unfold I9.K Kf; exact le_sup_right
  have hK : h ∈ Gal D.K := by
    rw [hD.2.1]
    unfold Kf
    refine ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨?_, ?_⟩,
      gal_anti hFD.2 hh⟩, ?_⟩
    · exact RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun x hx => by rw [← e x (hKsub (Lle hx)), gL x hx, AlgEquiv.one_apply]
    · exact RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun x hx => by rw [← e x (hKsub (kle hx)), gk x hx, AlgEquiv.one_apply]
    · exact RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun x hx => by rw [← e x (hKsub (cle hx)), gc x hx, AlgEquiv.one_apply]
  have hσM : ∀ x ∈ d6.Mt, h x = σ x := fun x hx => by
    rw [← e x (le_sup_right (a := d9.K) hx)]; exact gM x hx
  have hk : σ⁻¹ * h ∈ Gal d6.Mt := RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun x hx => by
    rw [AlgEquiv.mul_apply, hσM x hx, inv_app]
  obtain ⟨hkp, hc0, hw0⟩ := (d6.hMt _).1 hk
  have eh : h = σ * (σ⁻¹ * h) := by group
  refine ⟨h, hK, ?_, ?_⟩
  · rw [eh, d6.cocyc σ hσ _ hkp, hc0, mul_zero, add_zero, hca]
  · rw [eh]
    apply omega_eq_one_iff_apply_sqrt.2
    rw [AlgEquiv.mul_apply, omega_eq_one_iff_apply_sqrt.1 hw0, omega_eq_one_iff_apply_sqrt.1 hωa]

theorem cosets2 (hyp : ArtinGaloisProofs.F0_final.DatumExistenceHypotheses) {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) :
    ∃ t : Fin B.p → AbsGaloisRat, Cosets D.K (D.K ⊔ (D.F ⊔ d6.M)) t := by
  choose t ht hc hw using fun a : Fin B.p => onto_K2 (d6 := d6) hyp hD ((a : ℕ) : ZMod B.p)
  have : NeZero B.p := ⟨(Fact.out : B.p.Prime).ne_zero⟩
  have hkp := kp_le_K_of_datumOf hD
  refine ⟨t, ht, fun a b hab => ?_, fun g hg => ?_⟩
  · have hM := (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.1 (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.1 hab).2).2
    have h0 := ((d6.hM _).1 hM).2
    rw [c_sub d6 (gal_anti hkp (ht a)) (gal_anti hkp (ht b)) (hw a), hc a, hc b, sub_eq_zero] at h0
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h0
    rw [Nat.mod_eq_of_lt b.2, Nat.mod_eq_of_lt a.2] at this
    exact Fin.ext this.symm
  · refine ⟨⟨(d6.c g).val, ZMod.val_lt _⟩, ?_⟩
    have hK := mul_mem (inv_mem (ht ⟨(d6.c g).val, ZMod.val_lt _⟩)) hg
    refine ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨hK, ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨gal_anti D.hFK hK,
      (d6.hM _).2 ⟨gal_anti hkp hK, ?_⟩⟩⟩
    rw [c_sub d6 (gal_anti hkp (ht _)) (gal_anti hkp hg) (hw _), hc, Fin.val_mk, ZMod.natCast_zmod_val, sub_self]

end psi

end ArtinGaloisProofs.F0_final
