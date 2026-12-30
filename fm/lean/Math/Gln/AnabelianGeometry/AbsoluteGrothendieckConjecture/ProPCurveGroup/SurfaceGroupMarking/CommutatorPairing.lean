import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.SurfaceRelation

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open scoped commutatorElement

section
variable {P : Type} [Group P]

def commutatorAbelianizationHom (a : P) : Abelianization P →* Subgroup.center (P ⧸ mk_L P 2) :=
  Abelianization.lift (commutatorRightCentralHom 0 (Subgroup.mem_top a))

theorem commutatorAbelianizationHom_of (a b : P) :
    ((commutatorAbelianizationHom a (Abelianization.of b) : Subgroup.center (P ⧸ mk_L P 2)) : P ⧸ mk_L P 2) =
      ((⁅a, b⁆ : P) : P ⧸ mk_L P 2) := by
  rw [commutatorAbelianizationHom, Abelianization.lift_apply_of]
  rfl

def commutatorPairingHom : P →* (Abelianization P →* Subgroup.center (P ⧸ mk_L P 2)) where
  toFun := commutatorAbelianizationHom
  map_one' := Abelianization.hom_ext _ _ (MonoidHom.ext fun b => Subtype.ext (by
    rw [MonoidHom.comp_apply, commutatorAbelianizationHom_of, commutatorElement_one_left]
    rfl))
  map_mul' a a' := Abelianization.hom_ext _ _ (MonoidHom.ext fun b => Subtype.ext (by
    rw [MonoidHom.comp_apply, commutatorAbelianizationHom_of, MonoidHom.comp_apply, MonoidHom.mul_apply, Subgroup.coe_mul,
      commutatorAbelianizationHom_of, commutatorAbelianizationHom_of]
    exact mk_mul_left (j := 0) (Subgroup.mem_top a') b))

def mk_lam : Abelianization P →* Abelianization P →* Subgroup.center (P ⧸ mk_L P 2) :=
  Abelianization.lift commutatorPairingHom

theorem mk_lam_of (a b : P) :
    ((mk_lam (Abelianization.of a) (Abelianization.of b) : Subgroup.center (P ⧸ mk_L P 2)) : P ⧸ mk_L P 2) =
      ((⁅a, b⁆ : P) : P ⧸ mk_L P 2) := by
  rw [mk_lam, Abelianization.lift_apply_of]
  exact commutatorAbelianizationHom_of a b

theorem mk_lam_self (a : P) : mk_lam (Abelianization.of a) (Abelianization.of a) = 1 :=
  Subtype.ext (by rw [mk_lam_of, commutatorElement_self]; rfl)

theorem mk_lam_swap (a b : P) :
    mk_lam (Abelianization.of b) (Abelianization.of a) = (mk_lam (Abelianization.of a) (Abelianization.of b))⁻¹ :=
  Subtype.ext (by rw [mk_lam_of, Subgroup.coe_inv, mk_lam_of, ← QuotientGroup.mk_inv, commutatorElement_inv])

theorem mk_lam_pow {q : ℕ} (hq : ∀ z : P, z ^ q = 1) (a b : P) :
    mk_lam (Abelianization.of a) (Abelianization.of b) ^ (q : ℤ) = 1 := by
  rw [zpow_natCast, ← map_pow, ← map_pow, hq, map_one, map_one]

theorem mk_lam_exp {m : ℕ} (f : Fin m → P) (v w : Fin m → ℤ) :
    mk_lam (∏ i, (Abelianization.of (f i)) ^ v i) (∏ k, (Abelianization.of (f k)) ^ w k) =
      ∏ i, ∏ k, mk_lam (Abelianization.of (f i)) (Abelianization.of (f k)) ^ (v i * w k) := by
  have hL : mk_lam (∏ i, (Abelianization.of (f i)) ^ v i) = ∏ i, mk_lam (Abelianization.of (f i)) ^ v i := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => map_zpow _ _ _
  rw [hL, MonoidHom.finsetProd_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hz : (mk_lam (Abelianization.of (f i)) ^ v i) (∏ k, (Abelianization.of (f k)) ^ w k) =
      (mk_lam (Abelianization.of (f i)) (∏ k, (Abelianization.of (f k)) ^ w k)) ^ v i := rfl
  rw [hz, map_prod, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_zpow, ← zpow_mul, mul_comm]

end

theorem mk_zpow_mod {Z : Type} [Group Z] {q : ℕ} {z : Z} (hz : z ^ (q : ℤ) = 1) {a b : ℤ}
    (h : (a : ZMod q) = b) : z ^ a = z ^ b := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b q).1 h
  have e : b = a + q * t := by linarith
  rw [e, zpow_add, zpow_mul, hz, one_zpow, mul_one]

theorem mk_sym {Z : Type} [CommGroup Z] {m q : ℕ} (lam : Fin m → Fin m → Z) (hq : ∀ i k, lam i k ^ (q : ℤ) = 1)
    (hself : ∀ i, lam i i = 1) (hanti : ∀ i k, lam k i = (lam i k)⁻¹) (C : Fin m → Fin m → ℤ)
    (hC : ∀ i k, ((C i k : ℤ) : ZMod q) = C k i) : ∏ i, ∏ k, lam i k ^ C i k = 1 := by
  have h1 : ∀ i k, lam i k ^ C i k = (if i < k then lam i k ^ C i k else 1) * (if k < i then lam i k ^ C i k else 1) := by
    intro i k
    rcases lt_trichotomy i k with h | h | h
    · rw [if_pos h, if_neg (lt_asymm h), mul_one]
    · subst h; rw [if_neg (lt_irrefl _), one_mul, hself, one_zpow]
    · rw [if_neg (lt_asymm h), if_pos h, one_mul]
  have h2 : ∏ i, ∏ k, (if k < i then lam i k ^ C i k else 1) =
      (∏ i, ∏ k, (if i < k then lam i k ^ C i k else 1))⁻¹ := by
    rw [Finset.prod_comm, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs with h
    · rw [hanti i k, inv_zpow, mk_zpow_mod (hq i k) (hC k i)]
    · rw [inv_one]
  rw [show (∏ i, ∏ k, lam i k ^ C i k) = ∏ i, ∏ k, ((if i < k then lam i k ^ C i k else 1) *
      (if k < i then lam i k ^ C i k else 1)) from
    Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k _ => h1 i k]
  simp only [Finset.prod_mul_distrib]
  rw [h2, mul_inv_cancel]

end AbsoluteGrothendieck.CurveSurfaceGroup
