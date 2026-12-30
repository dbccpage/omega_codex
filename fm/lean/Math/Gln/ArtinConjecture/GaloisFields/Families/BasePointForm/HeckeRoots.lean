import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.Statement
import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.UnramifiedParameters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedParameterAlgebra
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
open ArtinGalois.Fam
open LocalCorrespondence (lf)
variable {B : Base} {D : Datum B}

theorem iso_charpoly {x : LocalCorrespondence.LF} {n : ℕ} {V U : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.Iso V U) (hU : U.Unr) :
    V.N = 0 ∧ ∀ w, (V.ρ w).charpoly = (U.ρ w).charpoly := by
  obtain ⟨X, hN, hρ⟩ := h
  refine ⟨?_, fun w => ?_⟩
  · rw [hU.1, zero_mul] at hN
    exact X.isUnit.mul_right_eq_zero.1 hN.symm
  · have e : U.ρ w = X.val * V.ρ w * X⁻¹.val := by rw [← hρ w, mul_assoc, Units.mul_inv, mul_one]
    rw [e, Matrix.coe_units_inv, Matrix.charpoly_units_conj]

theorem par (hs : StrongMultiplicityOneHypothesis) (A : F0 D) {η : A.Wax →* (Ql B.p)ˣ} {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : A.IsPi η φ)
    {ar ε r} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) (w : RamanujanSelberg.Pl D.K) :
    (∃ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V) ∧ ∀ V a, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → SatAt w φ a →
      V.Unr ∧ ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = a := by
  obtain ⟨hc, hb, -, -⟩ := h
  obtain ⟨hV, -, hsat⟩ := (hs D.K D.N φ B.fp.out.pos ⟨hc, hb.1⟩).1 ar ε r hL w
  exact ⟨hV, fun V a hp ha => (hsat V a hp).1 ha⟩

theorem model {K : Fld} [NumberField K] (v : RamanujanSelberg.Pl K) (P : Ideal Zb) (hP : P.IsMaximal) (hu : P.under (𝓞 K) = v.asIdeal) :
    ∃ (i : Qb →+* (lf v).Kb) (θ : (lf v).W ≃* WeilDeligneTheory.WW K P), RegularReciprocity.St.Over v i ∧ (∀ w, RegularReciprocity.St.IsWeilGroupImage i w (θ w).1) ∧
      (∀ w, WeilDeligneTheory.deg K P (θ w).1 = LocalCorrespondence.LF.deg w) := by
  let pt : WeilDeligneTheory.Pt := ⟨K, inferInstance, v, P, hP, hu⟩
  let c : pt.K ≃+* (lf v).K := RingEquiv.refl _
  obtain ⟨⟨pt', c', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩, h, hc⟩ :=
    LocalCorrespondence.Fin0.modelExistsAtPoint_holds (lf v) pt c ⟨fun _ => rfl, rfl⟩
  dsimp only at h
  subst h
  dsimp only at hc
  subst hc
  exact ⟨ι', θ', fun a => alg' a, fun w z => eq' w z, fun w => deg' w⟩

theorem frob_lift {K : Fld} [NumberField K] {w : RamanujanSelberg.Pl K} {P : Ideal Zb} {f : AbsGaloisRat} (hP : Lies P w) (hf : IsFrob K P f) :
    ∃ (i : Qb →+* (lf w).Kb) (w0 : (lf w).W), RegularReciprocity.St.Over w i ∧ RegularReciprocity.St.IsWeilGroupImage i w0 f⁻¹ ∧ LocalCorrespondence.LF.deg w0 = -1 := by
  haveI := hP.1
  obtain ⟨i, θ, hi, himg, hdeg⟩ := model w P hP.1 hP.2
  have h1 : WeilDeligneTheory.IsDeg K P f 1 := WeilDeligneTheory.frob_iff.1 hf
  have h2 := h1.inv
  have hm : f⁻¹ ∈ WeilDeligneTheory.WW K P := WeilDeligneTheory.mem_weilGroup_iff_exists_isDeg.2 ⟨_, h2⟩
  refine ⟨i, θ.symm ⟨f⁻¹, hm⟩, hi, ?_, ?_⟩
  · have := himg (θ.symm ⟨f⁻¹, hm⟩)
    rw [MulEquiv.apply_symm_apply] at this
    exact this
  · rw [← hdeg, MulEquiv.apply_symm_apply]
    exact h2.deg_eq

theorem satAll (hI : AutomorphicInputs) (A : F0 D) {η : A.Wax →* (Ql B.p)ˣ} {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : A.IsPi η φ)
    {w : RamanujanSelberg.Pl D.K} {P : Ideal Zb} {f : AbsGaloisRat} {a : Multiset ℂ} (hpw : (B.p : 𝓞 D.K) ∉ w.asIdeal)
    (hP : Lies P w) (hf : IsFrob D.K P f) (ha : SatAt w φ a) : hp B a = A.Pol η f⁻¹ := by
  obtain ⟨ar, ε, r, hL⟩ := hI.llc.2.2.1
  obtain ⟨⟨V, hV⟩, hVa⟩ := par hI.smo A h hL w
  obtain ⟨uV, rV⟩ := hVa V a hV ha
  obtain ⟨σ, hσ, hiso⟩ := hV
  obtain ⟨hN, hcp⟩ := iso_charpoly hiso uV
  obtain ⟨i, w0, hi, himg, hd⟩ := frob_lift hP hf
  obtain ⟨hc, hb, -, -⟩ := h
  obtain ⟨Φ, t, u, X, dΦ, -, -, -, hu, hcomm, -, hrel⟩ := (hb.2.2.2 ar ε r hL w σ i hσ hi).1 hpw
  have da : LocalCorrespondence.LF.deg (Φ⁻¹ * w0) = 0 := by
    rw [F13_zero.deg_mul, F13_zero.deg_inv, dΦ, hd]; rfl
  have e0 : Φ ^ (1 : ℤ) * (Φ⁻¹ * w0) = w0 := by rw [_root_.zpow_one, mul_inv_cancel_left]
  have e := hrel 1 (Φ⁻¹ * w0) f⁻¹ da (by rw [e0]; exact himg)
  rw [e0, hN, smul_zero, IsNilpotent.exp_zero, mul_one, _root_.zpow_one] at e
  have hn1 : LocalCorrespondence.LF.nrm (0 : ℂ) w0 = 1 := by simp [LocalCorrespondence.LF.nrm]
  rw [hn1, one_smul] at e
  set M := (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) f⁻¹).val with hM
  have e2 : M.map (B.iC : Ql B.p →+* ℂ) = X.val * ((r (lf w) _ σ).ρ w0 * u.val) * X⁻¹.val := by
    rw [← e, mul_assoc, Units.mul_inv, mul_one]; rfl
  have hroots : (M.charpoly.map (B.iC : Ql B.p →+* ℂ)).roots = a := by
    rw [← Matrix.charpoly_map, e2, Matrix.coe_units_inv, Matrix.charpoly_units_conj,
      charpoly_mul_unip (hcomm w0).symm hu, hcp, rV w0 hd]
  rw [F0.Pol, charpolyRev_roots, hp]
  rw [← hroots, (IsAlgClosed.splits M.charpoly).roots_map, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => ?_)
  simp

end ArtinGaloisProofs.UnramifiedParameterAlgebra
