import Gln.ArtinConjecture.GaloisFields.Families.DatumGalois.Splitting
set_option autoImplicit false
open scoped Classical Pointwise NumberField
open DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum ReflectionTowerDatum Ground CycExt Kf sqrtF TotReal)
noncomputable section
namespace ArtinGaloisProofs.F0K_gal

theorem max_smul {P : Ideal Zb} (hP : P.IsMaximal) (g : AbsGaloisRat) : (g • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_equiv _

theorem nat_mem {X : Fld} {P Q : Ideal Zb} (h : LieOverSamePlace X P Q) (n : ℕ) (hn : (n : Zb) ∈ P) : (n : Zb) ∈ Q := by
  have h1 : (n : 𝓞 X) ∈ P.under (𝓞 X) := by
    change algebraMap (𝓞 X) Zb (n : 𝓞 X) ∈ P
    rwa [map_natCast]
  rw [show P.under (𝓞 X) = Q.under (𝓞 X) from h] at h1
  change algebraMap (𝓞 X) Zb (n : 𝓞 X) ∈ Q at h1
  rwa [map_natCast] at h1

variable {B : ArtinGalois.Fam.Base} {d1 : I1} {d2 : I2 d1} {d3 : I3 B.p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
  {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9} {d11 : ReflectionTowerDatum d10}

theorem field_le_overfield_smallPlace : d6.M ≤ d6.Mt := fun x hx => ArtinGaloisProofs.b1_omega.mem_of_fix fun h hh => by
  obtain ⟨a, b, -⟩ := (d6.hMt h).1 hh
  exact RegularReciprocity.PadicHodgeComparison.mem_gal.1 ((d6.hM h).2 ⟨a, b⟩) x hx

theorem p_mem {D : ArtinGalois.Fam.Datum B} {P : Ideal Zb} (hP : ArtinGalois.Fam.Lies P D.vv) : (B.p : Zb) ∈ P := by
  have h : (B.p : 𝓞 D.kk) ∈ P.under (𝓞 D.kk) := by rw [hP.2]; exact D.hvv
  change algebraMap (𝓞 D.kk) Zb (B.p : 𝓞 D.kk) ∈ P at h
  rwa [map_natCast] at h

theorem small (hyp : ArtinGalois.Fam.F0_join.Hyp) {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) (P : Ideal Zb)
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
  obtain ⟨g, hgK, hgM⟩ := core hyp hD hτp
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

end ArtinGaloisProofs.F0K_gal
