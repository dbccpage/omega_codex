import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointSelection.ContinuityStatement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.DiagonalElement
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.UltrafilterLimits
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.LimitMap
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.HeckePolynomialSplitting
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.DegreeOnePlaces
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.FrobeniusPolynomialPowerRoots
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)

theorem below {A A' : Fld} [NumberField A] [NumberField A'] (h : A ≤ A') {w : RamanujanSelberg.Pl A'} {P : Ideal Zb}
    (hw : Lies P w) (hp : (Ideal.absNorm w.asIdeal).Prime) :
    ∃ v : RamanujanSelberg.Pl A, Lies P v ∧ LiesOverWithResidueDegree w v 1 ∧ ∀ g, IsFrob A' P g → IsFrob A P g := by
  letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A A' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hu : w.asIdeal.under (𝓞 A) = P.under (𝓞 A) := by
    rw [← hw.2, Ideal.under_under]
  have hprime : (P.under (𝓞 A)).IsPrime := by
    haveI := hw.1
    infer_instance
  have hne : P.under (𝓞 A) ≠ ⊥ := by
    rw [← hu]
    exact mt Ideal.eq_bot_of_comap_eq_bot w.ne_bot
  let v : RamanujanSelberg.Pl A := ⟨P.under (𝓞 A), hprime, hne⟩
  have hdvd : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm w.asIdeal := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
    exact AddSubgroup.card_dvd_of_injective
      (Ideal.quotientMap (I := v.asIdeal) w.asIdeal (algebraMap (𝓞 A) (𝓞 A')) (hu.ge : v.asIdeal ≤ _)).toAddMonoidHom
      (Ideal.quotientMap_injective' (H := (hu.ge : v.asIdeal ≤ _)) (hu.le : w.asIdeal.comap _ ≤ v.asIdeal))
  have he : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal :=
    (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left fun h1 => hprime.ne_top (Ideal.absNorm_eq_one_iff.1 h1)
  refine ⟨v, ⟨hw.1, rfl⟩, ⟨⟨P, hw.1, hw.2, rfl⟩, by rw [pow_one, he]⟩, fun g hg => ⟨CharactersWithLocalConditions.Gal_anti h hg.1, fun x => ?_⟩⟩
  have e : DworkFamily.St.qN A P = DworkFamily.St.qN A' P := by
    unfold DworkFamily.St.qN
    rw [hw.2]
    exact he
  rw [e]
  exact hg.2 x

theorem fin_p {K : Fld} [NumberField K] {p : ℕ} (hp : p ≠ 0) : {w : RamanujanSelberg.Pl K | (p : 𝓞 K) ∈ w.asIdeal}.Finite := by
  refine (Ideal.finite_factors (I := Ideal.span {(p : 𝓞 K)}) (by simpa using hp)).subset fun w hw => ?_
  exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hw)

theorem powRoots_one {R : Type} [CommRing R] [IsDomain R] {N : ℕ} {P Q : R[X]} (h : PowRoots N 1 P Q) : Q = P := by
  obtain ⟨α, h1, h2⟩ := h (AlgebraicClosure (FractionRing R))
    ((algebraMap (FractionRing R) _).comp (algebraMap R (FractionRing R)))
  refine Polynomial.map_injective
    ((algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).comp (algebraMap R (FractionRing R)))
    ((RingHom.injective (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)))).comp
      (IsFractionRing.injective R (FractionRing R))) ?_
  simp only [pow_one] at h2
  exact h2.trans h1.symm

theorem main [CanP] (hO : CoefficientRingProperties) {B : Base} {D D' : Datum B} {c : Coef B} {A : F0 D} {A' : F0 D'} {f : ℕ}
    (Y : Cyc A A' f) {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕0 : FamilyThroughAnchor 𝔊 φ0} (a : Axis A 𝓕0) {𝔊' : Loci D' c}
    {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ} {𝓕' : FamilyThroughAnchor 𝔊' φ0'} {t0 : 𝓕'.TT →+* 𝓕0.TT} (hs : D.S0p) (hs' : D'.S0p)
    (hBC : IsFamilyBaseChangeMap 𝓕' 𝓕0 Y.L t0) {w : RamanujanSelberg.Pl D'.K} {P : Ideal Zb} {g : AbsGaloisRat} (hn : (Ideal.absNorm w.asIdeal).Prime)
    (hp : (B.p : 𝓞 D'.K) ∉ w.asIdeal) (hP : Lies P w) (hg : IsFrob D'.K P g) :
    a.α (t0 (Eof D'.N (𝓕'.FamilyHeckePolynomial fun _ => w))) = Eof B.p (A.InducedAxisMatrix c g⁻¹).charpolyRev := by
  have hKK : D.K ≤ D'.K := Y.hK ▸ le_sup_left
  obtain ⟨v, hv, hov, hfr⟩ := below hKK hP hn
  have hpv : (B.p : 𝓞 D.K) ∉ v.asIdeal := by
    intro h
    refine hp ?_
    rw [← hv.2, Ideal.under_def, Ideal.mem_comap, map_natCast] at h
    rw [← hP.2, Ideal.under_def, Ideal.mem_comap, map_natCast]
    exact h
  have h1 : (𝓕'.FamilyHeckePolynomial fun _ => w).map t0 = 𝓕0.FamilyHeckePolynomial fun _ => v :=
    powRoots_one (hBC.1.2 (fun _ => w) (fun _ => v) 1 (ArtinGaloisProofs.FamilyInductionBase.off_const hs' w hp)
      (ArtinGaloisProofs.FamilyInductionBase.off_const hs v hpv) (Eventually.of_forall fun _ => hov))
  have h2 : (𝓕0.FamilyHeckePolynomial fun _ => v).map a.α = (A.InducedAxisMatrix c g⁻¹).charpolyRev := by
    ext i : 1
    refine ArtinGaloisProofs.F8R_S.iwLim_unique (ArtinGaloisProofs.F8R_S.ok_of_coefficientRingProperties hO c).fin
      (a.αH (fun _ => v) (ArtinGaloisProofs.FamilyInductionBase.off_const hs v hpv) (fun _ => P) (fun _ => g) (fun _ => ⟨hv, hfr g hg⟩) i) ?_
    intro U k
    exact Eventually.of_forall fun n => by simp only [sub_self, map_zero, zero_mem]
  rw [ArtinGaloisProofs.F8E_8b.ringHom_eisensteinInvariant, ArtinGaloisProofs.F8E_8b.ringHom_eisensteinInvariant, h1, h2]

end ArtinGaloisProofs.FrobeniusPolynomialPowerRoots

theorem ArtinGalois.Fam.CharacterContinuity.pAxFrob_holds : ArtinGalois.Fam.CharacterContinuity.PAxFrob := by
  unfold ArtinGalois.Fam.CharacterContinuity.PAxFrob ArtinGalois.Fam.ForallCyclicExtensionSetting
  intro _ hUp hO hS hFk B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hSd hSd' hOm hBC w P g hnull hPg
  have hfin := (ArtinGaloisProofs.FrobeniusPolynomialPowerRoots.fin_p (K := D'.K) B.fp.out.ne_zero).preimage hnull.1.injOn
  refine Filter.Eventually.mono (hfin.compl_mem_hyperfilter : _) fun m hm => ?_
  exact ArtinGaloisProofs.FrobeniusPolynomialPowerRoots.main hO Y a hSd.2.1 hSd'.2.1 hBC (hnull.2.1 m) hm (hPg m).1 (hPg m).2
