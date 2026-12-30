import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.FiniteOrderCharacters
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.EisensteinPolynomial
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.ArithmeticFrobenius
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.UnitaryHalfTwist
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.Families.AxisMap.CompletedGroupRings
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CharFieldExtFamilyAxis
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

theorem map_qz_of_isUnit₂ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {x : R} (hx : IsUnit x) (e : ℤ) :
    f (ringZPow x e) = ringZPow (f x) e := by
  obtain ⟨u, rfl⟩ := hx
  have : f ↑u = (Units.map (f : R →* S) u : S) := rfl
  unfold ringZPow
  split_ifs
  · exact map_pow _ _ _
  · rw [map_pow, this, Ring.inverse_unit, Ring.inverse_unit]; rfl

theorem qz_coe_unit_eq_zpow {R : Type} [CommRing R] (u : Rˣ) (e : ℤ) : ringZPow (u : R) e = ((u ^ e : Rˣ) : R) := by
  unfold ringZPow
  split_ifs with he
  · conv_rhs => rw [← Int.toNat_of_nonneg he, zpow_natCast, Units.val_pow_eq_pow_val]
  · conv_rhs => rw [← neg_neg e, ← Int.toNat_of_nonneg (show 0 ≤ -e by omega), zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val]
    rw [Ring.inverse_unit]

variable [CanP] {B : Base} {D : Datum B} (A : F0 D) (c : Coef B) {K2 : Fld} [NumberField K2] (h : D.kF ≤ K2)

theorem exists_frob (w : RamanujanSelberg.Pl K2) : ∃ P f, Lies P w ∧ IsFrob K2 P f := by
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.F8E_pol.exists_lies w
  obtain ⟨f, hf⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob (M := K2) P hP.1
  exact ⟨P, f, hP, hf⟩

def frob (w : RamanujanSelberg.Pl K2) : AbsGaloisRat := (exists_frob w).choose_spec.choose

theorem frob_spec (w : RamanujanSelberg.Pl K2) :
    ∃ P, Lies P w ∧ IsFrob K2 P (frob w) :=
  ⟨_, (exists_frob w).choose_spec.choose_spec⟩

theorem frob_mem (w : RamanujanSelberg.Pl K2) : frob w ∈ Gal K2 := (frob_spec w).choose_spec.2.1

def cI (w : RamanujanSelberg.Pl K2) : (A.AxisIwasawaAlgebra c)[X] := (A.InducedAxisMatrix c (frob w)⁻¹).charpolyRev

theorem charpolyRev_high {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) {i : ℕ} (hi : n < i) :
    M.charpolyRev.coeff i = 0 := by
  rcases subsingleton_or_nontrivial R with hs | hs
  · exact Subsingleton.elim _ _
  refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hi)
  rw [← Matrix.reverse_charpoly]
  refine le_trans M.charpoly.reverse_natDegree_le ?_
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem charpolyRev_zero {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    M.charpolyRev.coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]; exact Matrix.eval_charpolyRev

theorem charpolyRev_top {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (hu : IsUnit M.det) :
    IsUnit (M.charpolyRev.coeff n) := by
  rcases subsingleton_or_nontrivial R with hs | hs
  · exact isUnit_of_subsingleton _
  have hdeg : M.charpoly.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [← Matrix.reverse_charpoly, coeff_reverse, hdeg, revAt_le le_rfl, Nat.sub_self]
  rw [Matrix.det_eq_sign_charpoly_coeff] at hu
  exact isUnit_of_mul_isUnit_right hu

def heckeOperatorValue (w : RamanujanSelberg.Pl K2) (i : ℕ) : A.AxisIwasawaAlgebra c :=
  (-1) ^ i * ringZPow ((Ideal.absNorm w.asIdeal : ℕ) : A.AxisIwasawaAlgebra c) (((i * B.b : ℕ) : ℤ) - ((i * (i - 1) / 2 : ℕ) : ℤ)) *
    (cI A c w).coeff i

theorem absNorm_coprime {w : RamanujanSelberg.Pl K2} (hw : (B.p : 𝓞 K2) ∉ w.asIdeal) : Nat.Coprime (Ideal.absNorm w.asIdeal) B.p := by
  refine Nat.Coprime.symm (B.fp.out.coprime_iff_not_dvd.2 fun hd => hw ?_)
  have : w.asIdeal.IsMaximal := w.isMaximal
  let : Field (𝓞 K2 ⧸ w.asIdeal) := Ideal.Quotient.field _
  have : Finite (𝓞 K2 ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' B.p hd
  have hx0 : x ≠ 0 := fun h0 => by
    rw [h0, addOrderOf_zero] at hx
    exact B.fp.out.one_lt.ne hx
  have := addOrderOf_nsmul_eq_zero x
  rw [hx, nsmul_eq_mul] at this
  have h1 := (mul_eq_zero.1 this).resolve_right hx0
  rwa [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem] at h1

theorem norm_natCast_one {m : ℕ} (hm : Nat.Coprime m B.p) : ‖(m : Ql B.p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.2 hm.symm

theorem q_unit (hO : CoefficientRingProperties) {w : RamanujanSelberg.Pl K2} (hw : (B.p : 𝓞 K2) ∉ w.asIdeal) {R : Type} [CommRing R] (f : c.O →+* R) :
    IsUnit ((Ideal.absNorm w.asIdeal : ℕ) : R) := by
  obtain ⟨⟨_, _, -, -, hu, -⟩, -⟩ := hO B c
  rw [← map_natCast f]
  refine ((hu _).2 ?_).map f
  push_cast
  exact norm_natCast_one (absNorm_coprime hw)

theorem heckeOperatorValue_zero (w : RamanujanSelberg.Pl K2) : heckeOperatorValue A c w 0 = 1 := by
  simp [heckeOperatorValue, ringZPow, cI, charpolyRev_zero]

theorem heckeOperatorValue_eq_zero_of_lt (w : RamanujanSelberg.Pl K2) {i : ℕ} (hi : B.p < i) : heckeOperatorValue A c w i = 0 := by
  simp [heckeOperatorValue, cI, charpolyRev_high _ hi]

theorem isUnit_heckeOperatorValue_top (hv : A.ValIn c) (hK : ∀ g ∈ Gal K2, g ∈ Gal D.K) (hO : CoefficientRingProperties) {w : RamanujanSelberg.Pl K2}
    (hw : (B.p : 𝓞 K2) ∉ w.asIdeal) : IsUnit (heckeOperatorValue A c w B.p) := by
  obtain ⟨u, hu⟩ := q_unit c hO hw (algebraMap c.O (A.AxisIwasawaAlgebra c))
  refine ((isUnit_one.neg.pow _).mul ?_).mul
    (charpolyRev_top _ (ArtinGaloisProofs.DescentMatchAlmostAll.det_unit A c hv (inv_mem (hK _ (frob_mem w)))))
  rw [← hu, qz_coe_unit_eq_zpow]
  exact Units.isUnit _

section maps
variable (j : WeightGroup D →* A.Wax) (hj : Continuous j)

def sig : WeightDiamondIwasawaAlgebra (D.noR K2 h) c →+* A.AxisIwasawaAlgebra c :=
  iwasawaAlgebraMap (RingHom.id _) (j.comp (MonoidHom.fst (WeightGroup D) (Dg (D.noR K2 h)))) (hj.comp continuous_fst)

instance subDn (n : ℕ) : Subsingleton (DiamondGroupModPow (D.noR K2 h) n) :=
  inferInstanceAs (Subsingleton (Fin 0 → ZMod (B.p ^ n)))

instance subsingleton_diamondGroup : Subsingleton (Dg (D.noR K2 h)) :=
  inferInstanceAs (Subsingleton (Fin 0 → ℤ_[B.p]))

def liftH (n : ℕ) : LevelWeightDiamondAlgebra (D.noR K2 h) c n →+* WeightDiamondIwasawaAlgebra (D.noR K2 h) c :=
  MonoidAlgebra.liftNCRingHom (inW (D.noR K2 h) c) (1 : DiamondGroupModPow (D.noR K2 h) n →* WeightDiamondIwasawaAlgebra (D.noR K2 h) c)
    fun _ _ => Commute.one_right _

theorem liftH_eq (n : ℕ) (s : LevelWeightDiamondAlgebra (D.noR K2 h) c n) : liftH c h n s = liftLevelToIwasawa (D.noR K2 h) c s := by
  have e1 : ∀ d : DiamondGroupModPow (D.noR K2 h) n, (1, diamondRepresentativeLift d) = (1 : WeightGroup (D.noR K2 h) × Dg (D.noR K2 h)) :=
    fun d => Prod.ext rfl (Subsingleton.elim _ _)
  unfold liftLevelToIwasawa
  simp only [e1, map_one, mul_one]
  let s' : MonoidAlgebra (WeightIwasawaAlgebra (D.noR K2 h) c) (DiamondGroupModPow (D.noR K2 h) n) := s
  change MonoidAlgebra.liftNCRingHom _ _ _ s' = ∑ e, inW (D.noR K2 h) c (MonoidAlgebra.coeff s' e)
  induction s' using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, Finset.sum_add_distrib]
  | single d a =>
    rw [Fintype.sum_subsingleton _ d]
    simp [MonoidAlgebra.liftNCRingHom]

def genV (n : ℕ) : Gen (D.noR K2 h) n → A.AxisIwasawaAlgebra c
  | Sum.inl (w, i) => heckeOperatorValue A c w.1 (i.val + 1)
  | Sum.inr w => Ring.inverse (heckeOperatorValue A c w.1 B.p)

theorem prime_notMem_asIdeal_of_Gn (hS : D.S0p) {n : ℕ} (w : PlaceOutsideLevel (D.noR K2 h) n) : (B.p : 𝓞 K2) ∉ w.1.asIdeal := fun hp => by
  obtain ⟨w, hw⟩ := w
  refine hw ?_
  have hle : D.F ≤ K2 := le_trans (show D.F ≤ D.kF from le_sup_right) h
  letI := ArtinGaloisProofs.F8B_loc.alg hle
  refine ⟨w.under (𝓞 D.F), Or.inl ((hS _).2 ?_), ?_⟩
  · change algebraMap (𝓞 D.F) (𝓞 K2) (B.p : 𝓞 D.F) ∈ w.asIdeal
    rw [map_natCast]; exact hp
  · exact ArtinGaloisProofs.F8B_loc.liesOver_under₄ hle w

variable (hS : D.S0p) (hv : A.ValIn c) (hK : ∀ g ∈ Gal K2, g ∈ Gal D.K) (hO : CoefficientRingProperties)

def heckeToAxisRing (n : ℕ) : AbstractLevelHeckeAlgebra (D.noR K2 h) c n →+* A.AxisIwasawaAlgebra c :=
  Ideal.Quotient.lift (heckeRelationIdeal (D.noR K2 h) c n)
    (MvPolynomial.eval₂Hom ((sig A c h j hj).comp (liftH c h n)) (genV A c h n)) fun x hx => by
      refine (Ideal.span_le (I := RingHom.ker _)).2 ?_ hx
      rintro _ ⟨w, rfl⟩
      have hN : (lastIndex₂ (D.noR K2 h)).val + 1 = B.p := Nat.sub_add_cancel B.fp.out.one_le
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, MvPolynomial.eval₂Hom_X', map_one, genV, hN]
      rw [Ring.mul_inverse_cancel _ (isUnit_heckeOperatorValue_top A c hv hK hO (prime_notMem_asIdeal_of_Gn h hS w)), sub_self]

theorem phn_algebraMap (n : ℕ) (s : LevelWeightDiamondAlgebra (D.noR K2 h) c n) :
    heckeToAxisRing A c h j hj hS hv hK hO n (algebraMap _ (AbstractLevelHeckeAlgebra (D.noR K2 h) c n) s) = sig A c h j hj (liftLevelToIwasawa (D.noR K2 h) c s) := by
  rw [← liftH_eq]
  exact MvPolynomial.eval₂Hom_C _ _ s

theorem heckeToAxis_heckeOp (n : ℕ) (w : PlaceOutsideLevel (D.noR K2 h) n) (i : ℕ) :
    heckeToAxisRing A c h j hj hS hv hK hO n (T (D.noR K2 h) c n w i) = heckeOperatorValue A c w.1 i := by
  unfold T
  split_ifs with h1 h0
  · change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X _) = _
    rw [MvPolynomial.eval₂Hom_X']
    simp [genV, Nat.sub_add_cancel h1.1]
  · subst h0; rw [map_one, heckeOperatorValue_zero]
  · rw [map_zero, heckeOperatorValue_eq_zero_of_lt A c w.1 (lt_of_not_ge fun hle => h1 ⟨Nat.pos_of_ne_zero h0, hle⟩)]

theorem map_phn_Hn_eq_cI (n : ℕ) (w : PlaceOutsideLevel (D.noR K2 h) n) :
    (LevelHeckePolynomial (D.noR K2 h) c n w).map (heckeToAxisRing A c h j hj hS hv hK hO n) = cI A c w.1 := by
  ext i
  simp only [LevelHeckePolynomial, coeff_map, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range ((D.noR K2 h).N + 1))]
  split_ifs with hi
  · have hw := prime_notMem_asIdeal_of_Gn h hS w
    have hq := q_unit c hO hw (((algebraMap (LevelWeightDiamondAlgebra (D.noR K2 h) c n) (AbstractLevelHeckeAlgebra (D.noR K2 h) c n)).comp
      (algebraMap (WeightIwasawaAlgebra (D.noR K2 h) c) (LevelWeightDiamondAlgebra (D.noR K2 h) c n))).comp (algebraMap c.O (WeightIwasawaAlgebra (D.noR K2 h) c)))
    obtain ⟨u, hu⟩ := q_unit c hO hw (algebraMap c.O (A.AxisIwasawaAlgebra c))
    rw [map_mul, map_mul, map_pow, map_neg, map_one, heckeToAxis_heckeOp, map_qz_of_isUnit₂ _ hq, map_natCast]
    unfold heckeOperatorValue
    rw [← hu, qz_coe_unit_eq_zpow, qz_coe_unit_eq_zpow]
    rw [show ((i * (i - 1) / 2 : ℕ) : ℤ) - ((i * B.b : ℕ) : ℤ) =
      -(((i * B.b : ℕ) : ℤ) - ((i * (i - 1) / 2 : ℕ) : ℤ)) by ring, zpow_neg]
    rw [mul_assoc ((-1) ^ i), mul_comm (((u ^ (_ : ℤ))⁻¹ : (A.AxisIwasawaAlgebra c)ˣ) : A.AxisIwasawaAlgebra c), ← mul_assoc, ← mul_assoc, ← mul_assoc]
    rw [← pow_add, Even.neg_one_pow ⟨i, rfl⟩, one_mul, mul_assoc, mul_comm ((cI A c w.1).coeff i), ← mul_assoc]
    simp
  · rw [map_zero, cI, charpolyRev_high _ (by simpa [Datum.N] using hi)]

end maps
end ArtinGaloisProofs.CharFieldExtFamilyAxis
