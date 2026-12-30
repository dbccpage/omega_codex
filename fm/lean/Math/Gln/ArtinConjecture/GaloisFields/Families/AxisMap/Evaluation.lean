import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.FiniteOrderCharacters
import Gln.ArtinConjecture.GaloisFields.Families.AxisMap.HeckeAlgebraMap
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CharFieldExtFamilyAxis
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

theorem hp_coeff (B : Base) (a : Multiset ℂ) (i : ℕ) :
    (hp B a).coeff i = (-1) ^ i * B.iC.symm (a.esymm i) := by
  induction a using Multiset.induction_on generalizing i with
  | empty =>
    cases i with
    | zero => simp [hp, Multiset.esymm]
    | succ i => simp [hp, Multiset.esymm, coeff_one, Multiset.powersetCard_zero_right]
  | cons z s ih =>
    have e : hp B (z ::ₘ s) = hp B s - C (B.iC.symm z) * (X * hp B s) := by
      simp only [hp, Multiset.map_cons, Multiset.prod_cons]; ring
    rw [e, coeff_sub, coeff_C_mul]
    cases i with
    | zero => rw [coeff_X_mul_zero, mul_zero, sub_zero, ih]; simp [Multiset.esymm]
    | succ i =>
      have es : (z ::ₘ s).esymm (i + 1) = s.esymm (i + 1) + z * s.esymm i := by
        simp [Multiset.esymm, Multiset.powersetCard_cons, Function.comp_def, Multiset.sum_map_mul_left]
      rw [coeff_X_mul, ih, ih, es, map_add, map_mul]
      ring

theorem charpolyRev_map' {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : (M.map f).charpolyRev = M.charpolyRev.map f := by
  unfold Matrix.charpolyRev
  rw [← coe_mapRingHom, RingHom.map_det]
  congr 1
  ext a b
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

variable [CanP] {B : Base} {D : Datum B} (A : F0 D) (c : Coef B)

theorem norm_O (o : c.O) : ‖(o : Ql B.p)‖ ≤ 1 := by
  have h := o.2.2
  exact (Valuation.mem_valuationSubring_iff _ _).1 h

theorem norm_p : ‖(B.p : Ql B.p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem mid_of_isCharFieldExtension {K2 : Fld} (h : D.kF ≤ K2) (hkw : A.IsCharFieldExtension K2) : A.Mid K2 := by
  obtain ⟨g, hg, hc, hw⟩ := A.onto 1 1 (Or.inl rfl)
  refine ⟨⟨h, g, (hkw g).2 ⟨hg, hw⟩, hc, hw⟩, ?_⟩
  intro x hx
  rw [← InfiniteGalois.fixedField_fixingSubgroup A.TildeCompositumField, IntermediateField.mem_fixedField_iff]
  intro g hg
  obtain ⟨hgK, hgt⟩ := (ArtinGaloisProofs.DescentMatchAlmostAll.gal_sup D.K A.Mt).1 hg
  exact (IntermediateField.mem_fixingSubgroup_iff K2 g).1 ((hkw g).2 ⟨hgK, ((A.hMt g).1 hgt).2.2⟩) x hx

variable {K2 : Fld} [NumberField K2] (h : D.kF ≤ K2) (j : WeightGroup D →* A.Wax) (hj : A.IsWeightToAxisArtinMap j)
  (hS : D.S0p) (hv : A.ValIn c) (hK : ∀ g ∈ Gal K2, g ∈ Gal D.K) (hO : CoefficientRingProperties)
  (η : A.Wax →* (Ql B.p)ˣ) (U : OpenSubgroup A.Wax) (hU : ∀ g ∈ U, η g = 1)

theorem evI_evU : A.EvI η (evU (O := Oof B c.Ep) η U hU) :=
  ⟨fun o => evU_algebraMap η U hU o, fun g => evU_of η U hU g⟩

theorem evSr_sig (χ : Arith (D.noR K2 h)) (hμ : χ.μ = η.comp j) (hδ : χ.δ = 1) :
    EvSr χ ((evU η U hU).comp (sig A c h j hj.1)) := by
  refine ⟨fun o => ?_, fun g => ?_, fun k => ?_⟩
  · have e : sig A c h j hj.1 (algebraMap c.O (WeightDiamondIwasawaAlgebra (D.noR K2 h) c) o) = algebraMap c.O (A.AxisIwasawaAlgebra c) o := by
      simp [sig, iwasawaAlgebraMap]
    rw [RingHom.comp_apply, e]; exact evU_algebraMap η U hU o
  · have e : sig A c h j hj.1 (gl g) = ArtinSoluble.Iwasawa.of c.O (j g.1) := by
      simp [sig, iwasawaAlgebraMap]
      rfl
    rw [RingHom.comp_apply, e, evU_of, hμ, hδ]; simp; rfl
  · let φc : WeightGroup D × Dg (D.noR K2 h) →* A.Wax := j.comp (MonoidHom.fst _ _)
    let U' : OpenSubgroup (WeightGroup D × Dg (D.noR K2 h)) :=
      ⟨U.toSubgroup.comap φc, U.isOpen'.preimage (hj.1.comp continuous_fst)⟩
    refine ⟨U', fun x hx => ?_⟩
    have e : ArtinSoluble.Iwasawa.proj U (sig A c h j hj.1 x) =
        ArtinSoluble.Iwasawa.levelMap c.O ⟨φc, hj.1.comp continuous_fst⟩ U' U (fun g hg => hg) (ArtinSoluble.Iwasawa.proj U' x) := by
      simp only [sig, iwasawaAlgebraMap, RingHom.comp_apply, ArtinSoluble.Iwasawa.mapCoeff_id]
      exact ArtinSoluble.Iwasawa.proj_push _ U' U _ x
    change ‖evU η U hU (sig A c h j hj.1 x)‖ ≤ _
    have z : ArtinSoluble.Iwasawa.proj U (sig A c h j hj.1 x) = 0 := e.trans ((congrArg _ hx).trans (map_zero _))
    have z' : evU η U hU (sig A c h j hj.1 x) = 0 := (congrArg (ArtinSoluble.Iwasawa.evalLevel (Oof B c.Ep).subtype η U hU) z).trans (map_zero _)
    exact le_of_eq_of_le ((congrArg norm z').trans norm_zero) (by positivity)

set_option maxHeartbeats 800000 in
theorem evS_sig (aS : WeightRingProperties) (n : ℕ) (χ : Arith (D.noR K2 h)) (hμ : χ.μ = η.comp j) (hδ : χ.δ = 1) :
    EvS χ n (((evU η U hU).comp (heckeToAxisRing A c h j hj.1 hS hv hK hO n)).comp
      (algebraMap (LevelWeightDiamondAlgebra (D.noR K2 h) c n) (AbstractLevelHeckeAlgebra (D.noR K2 h) c n))) := by
  obtain ⟨-, -, hχ, -⟩ := aS B (D.noR K2 h) c
  obtain ⟨⟨g, hg, -⟩, hcomp⟩ := (hχ χ).2 n (fun x => by rw [hδ]; rfl)
  have e : ((evU η U hU).comp (heckeToAxisRing A c h j hj.1 hS hv hK hO n)).comp
      (algebraMap (LevelWeightDiamondAlgebra (D.noR K2 h) c n) (AbstractLevelHeckeAlgebra (D.noR K2 h) c n)) = g := by
    ext s
    rw [hcomp _ g (evSr_sig A c h j hj η U hU χ hμ hδ) hg s]
    simp [phn_algebraMap]
  rw [e]; exact hg

variable {φ1 : RamanujanSelberg.G K2 B.p → ℂ}

theorem pol_at (hdesc : DescentsExistUnique) (hA : A.Ari η) (hmid : A.Mid K2) (hkw : A.IsCharFieldExtension K2) (hv : A.ValIn c)
    (h1 : A.IsDescE η K2 φ1) {w : RamanujanSelberg.Pl K2} (hw : (B.p : 𝓞 K2) ∉ w.asIdeal) {P : Ideal Zb} {f : AbsGaloisRat} (hP : Lies P w)
    (hf : IsFrob K2 P f) {a : Multiset ℂ} (ha : SatAt w φ1 a) :
    (A.InducedAxisMatrix c f⁻¹).charpolyRev.map (evU η U hU) = hp B a := by
  have hh := ((hdesc B D A η hA K2 hmid).2.2.2 φ1 w P f a h1 hw hP hf ha).2
  obtain ⟨hgK, hω⟩ := (hkw f).1 hf.1
  simp only [hω, if_true, pow_one, Multiset.map_id'] at hh
  rw [hh, F0.Pol, ← charpolyRev_map', ArtinGaloisProofs.DescentMatchAlmostAll.induced_axis_map_eq_indRep A c hv (evI_evU A c η U hU) (inv_mem hgK)]

theorem sat_val (hdesc : DescentsExistUnique) (hA : A.Ari η) (hmid : A.Mid K2) (hkw : A.IsCharFieldExtension K2) (hv : A.ValIn c)
    (h1 : A.IsDescE η K2 φ1) {w : RamanujanSelberg.Pl K2} (hw : (B.p : 𝓞 K2) ∉ w.asIdeal) {a : Multiset ℂ} (ha : SatAt w φ1 a)
    (hO : CoefficientRingProperties) {i : ℕ} (hi : i ≤ B.p) :
    evU η U hU (heckeOperatorValue A c w i) = B.iC.symm ((Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (i * (B.p - i)) * a.esymm i) := by
  obtain ⟨P, hP, hf⟩ := frob_spec w
  have e := congrArg (fun q => Polynomial.coeff q i) (pol_at A c η U hU hdesc hA hmid hkw hv h1 hw hP hf ha)
  simp only [coeff_map, hp_coeff] at e
  obtain ⟨u, hu⟩ := q_unit c hO hw (algebraMap c.O (A.AxisIwasawaAlgebra c))
  have hb : 2 * (i * (i - 1) / 2) = i * (i - 1) := Nat.mul_div_cancel' (Nat.even_mul_pred_self i).two_dvd
  have hle : i * (i - 1) / 2 ≤ i * B.b := by
    have hp := B.hp
    have : i * (i - 1) ≤ i * (2 * B.b) := Nat.mul_le_mul_left _ (by omega)
    have e2 : i * (2 * B.b) = 2 * (i * B.b) := by ring
    omega
  have hm : i * (B.p - i) = 2 * (i * B.b - i * (i - 1) / 2) := by
    rw [Nat.mul_sub 2, hb, B.hp]
    rcases i with _ | i
    · simp
    · simp only [Nat.add_sub_cancel, Nat.mul_sub, Nat.mul_add, mul_one]
      have e3 : (i + 1) * (2 * B.b) = 2 * ((i + 1) * B.b) := by ring
      omega
  have hz : ((i * B.b : ℕ) : ℤ) - ((i * (i - 1) / 2 : ℕ) : ℤ) = ((i * B.b - i * (i - 1) / 2 : ℕ) : ℤ) :=
    (Nat.cast_sub hle).symm
  have hq : (Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ 2 = ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by unfold RamanujanSelberg.q; positivity)]
    simp [RamanujanSelberg.q]
  unfold heckeOperatorValue
  rw [hz, show ringZPow ((Ideal.absNorm w.asIdeal : ℕ) : A.AxisIwasawaAlgebra c) ((i * B.b - i * (i - 1) / 2 : ℕ) : ℤ) =
    ((Ideal.absNorm w.asIdeal : ℕ) : A.AxisIwasawaAlgebra c) ^ (i * B.b - i * (i - 1) / 2) by simp [ringZPow]]
  rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_one, map_natCast, cI, e, hm, pow_mul, hq, map_mul, map_pow,
    map_natCast]
  rw [mul_assoc, mul_left_comm (((Ideal.absNorm w.asIdeal : ℕ) : Ql B.p) ^ _), ← mul_assoc, ← pow_add,
    Even.neg_one_pow ⟨i, rfl⟩, one_mul]

theorem evF_heckeToAxis (aS : WeightRingProperties) (hdesc : DescentsExistUnique) (hA : A.Ari η) (hmid : A.Mid K2) (hkw : A.IsCharFieldExtension K2)
    (h1 : A.IsDescE η K2 φ1) (χ : Arith (D.noR K2 h)) (hμ : χ.μ = η.comp j) (hδ : χ.δ = 1) (n : ℕ) :
    EvF (D := D.noR K2 h) n χ φ1 ((evU η U hU).comp (heckeToAxisRing A c h j hj.1 hS hv hK hO n)) := by
  refine ⟨evS_sig A c h j hj hS hv hK hO η U hU aS n χ hμ hδ, fun w i a _ hiN ha => ?_⟩
  rw [RingHom.comp_apply, heckeToAxis_heckeOp]
  exact sat_val A c η U hU hdesc hA hmid hkw hv h1 (prime_notMem_asIdeal_of_Gn h hS w) ha hO hiN

end ArtinGaloisProofs.CharFieldExtFamilyAxis
