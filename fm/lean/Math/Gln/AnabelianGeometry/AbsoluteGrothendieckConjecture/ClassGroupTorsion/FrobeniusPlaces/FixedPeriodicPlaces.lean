import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FrobeniusSemilinear.InvariantSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FrobeniusAutomorphism.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.DivisorCounting.OrbitSums

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord)
noncomputable section

theorem const_per (l : ℕ) [Fact l.Prime] (n : ℕ) (a : Fb l) :
    ∃ s : ℕ, 1 ≤ s ∧ a ^ (l ^ n) ^ s = a := by
  let T := iterateFrobeniusEquiv (Fb l) l n
  obtain ⟨s, hs, h⟩ := fr_alg (A := ZMod l) T (fun c => Function.mk_mem_periodicPts one_pos
    (RingHom.congr_fun (RingHom.ext_zmod (T.toRingHom.comp (algebraMap (ZMod l) (Fb l)))
      (algebraMap (ZMod l) (Fb l))) c)) (Algebra.IsIntegral.isIntegral a)
  have h1 : ∀ m : ℕ, T^[m] a = a ^ (l ^ n) ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]
      exact iterateFrobeniusEquiv_def _ _ _ _
  exact ⟨s, hs, (h1 s).symm.trans h⟩

section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem ord_pow_place_pow_apply {σ : F ≃+* F} {τ : Equiv.Perm (Place k F)}
    (hτ : ∀ (V : Place k F) (y : F), ord (τ V) (σ y) = ord V y) (m : ℕ) (V : Place k F) (y : F) :
    ord ((τ ^ m) V) ((σ ^ m) y) = ord V y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [ringEquiv_pow_succ_apply₃, pow_succ', Equiv.Perm.mul_apply, hτ, ih]

theorem ringEquiv_pow_apply_eq_self₂ {σ : F ≃+* F} {x : F} (hx : σ x = x) (m : ℕ) : (σ ^ m) x = x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [ringEquiv_pow_succ_apply₃, ih, hx]

theorem pow_apply_sub_algebraMap {σ : F ≃+* F} {Q : ℕ}
    (hσ : ∀ c : k, σ (algebraMap k F c) = algebraMap k F (c ^ Q)) {x : F} (hx : σ x = x) (m : ℕ)
    (a : k) : (σ ^ m) (x - algebraMap k F a) = x - algebraMap k F (a ^ Q ^ m) := by
  rw [map_sub, ringEquiv_pow_apply_eq_self₂ hx, Algebra.algebraMap_eq_smul_one, semilinear_pow_map_smul hσ, map_one,
    Algebra.algebraMap_eq_smul_one]

theorem exists_one_le_ord_sub_algebraMap (V : Place k F) {x : F} (hx : Transcendental k x) (h : ord V x = 0) :
    ∃ a : k, 1 ≤ ord V (x - algebraMap k F a) := by
  obtain ⟨a, ha⟩ := C.exists_value_thm V ((C.mem_iff_ord V x).2 h.ge)
  refine ⟨a, ((C.val_lt_one_iff V _).1 ha).resolve_left fun e => hx ?_⟩
  rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap a

theorem eq_of_one_le_ord_sub_algebraMap (V : Place k F) {x : F} {a b : k} (ha : 1 ≤ ord V (x - algebraMap k F a))
    (hb : 1 ≤ ord V (x - algebraMap k F b)) : a = b := by
  have h := C.ord_add_ge V (Or.inr hb) (g := -(x - algebraMap k F a)) (Or.inr (by rwa [C.ord_neg]))
  have e : x - algebraMap k F b + -(x - algebraMap k F a) = algebraMap k F (a - b) := by
    rw [map_sub]; ring
  rw [e, C.ord_const] at h
  simpa [sub_eq_zero] using h

theorem place_periodic_of_ord_ne_zero {σ : F ≃+* F} {τ : Equiv.Perm (Place k F)}
    (hτ : ∀ (V : Place k F) (y : F), ord (τ V) (σ y) = ord V y) {s : ℕ} (hs : 1 ≤ s) {y : F}
    (hy : (σ ^ s) y = y) {V : Place k F} (hV : ord V y ≠ 0) : ∃ m : ℕ, 1 ≤ m ∧ (τ ^ m) V = V := by
  have h : Inv (τ ^ s) (C.dv k y) := fun W => by
    rw [C.principalDivisor_apply₂, C.principalDivisor_apply₂, ← ord_pow_place_pow_apply hτ s W y, hy]
  refine ⟨s * Function.minimalPeriod (τ ^ s) V, Nat.mul_pos hs (minimalPeriod_pos_of_invariant_ne_zero h hV), ?_⟩
  rw [pow_mul]
  exact (perm_pow_apply_eq_iff_minimalPeriod_dvd _ _ V).2 dvd_rfl
end

variable (l : ℕ) [Fact l.Prime] {F : Type} [Field F] [Algebra (RatFunc (Fb l)) F]
  [FiniteDimensional (RatFunc (Fb l)) F] [Algebra (Fb l) F] [IsScalarTower (Fb l) (RatFunc (Fb l)) F]

theorem finite_places_fixed_by_pow (n : ℕ) (hn : 1 ≤ n) (σ : F ≃+* F)
    (hσ : ∀ c : Fb l, σ (algebraMap (Fb l) F c) = algebraMap (Fb l) F (c ^ l ^ n))
    (hx : σ (algebraMap (RatFunc (Fb l)) F RatFunc.X) = algebraMap (RatFunc (Fb l)) F RatFunc.X)
    (τ : Equiv.Perm (Place (Fb l) F))
    (hτ : ∀ (V : Place (Fb l) F) (y : F), ord (τ V) (σ y) = ord V y) :
    ∀ m : ℕ, 1 ≤ m → {V : Place (Fb l) F | (τ ^ m) V = V}.Finite := by
  intro m hm
  obtain ⟨R, -, hR⟩ := exists_finset_pow_prime_pow_eq_self l (j := n * m) (Nat.mul_pos hn hm)
  refine ((C.ord_finite (k := Fb l) (algebraMap (RatFunc (Fb l)) F RatFunc.X)).union
    (R.finite_toSet.biUnion fun a _ => C.ord_finite (k := Fb l)
      (algebraMap (RatFunc (Fb l)) F RatFunc.X - algebraMap (Fb l) F a))).subset fun V hV => ?_
  by_cases h : ord V (algebraMap (RatFunc (Fb l)) F RatFunc.X) = 0
  swap
  · exact Or.inl h
  obtain ⟨a, ha⟩ := exists_one_le_ord_sub_algebraMap V C.trans_X h
  have h1 := ord_pow_place_pow_apply hτ m V (algebraMap (RatFunc (Fb l)) F RatFunc.X - algebraMap (Fb l) F a)
  rw [show (τ ^ m) V = V from hV, pow_apply_sub_algebraMap hσ hx] at h1
  have h2 := eq_of_one_le_ord_sub_algebraMap V (h1 ▸ ha) ha
  refine Or.inr (Set.mem_biUnion ((hR a).2 (by rw [pow_mul]; exact h2)) ?_)
  rw [Function.mem_support]; omega

theorem exists_pow_fixes_place (n : ℕ) (σ : F ≃+* F)
    (hσ : ∀ c : Fb l, σ (algebraMap (Fb l) F c) = algebraMap (Fb l) F (c ^ l ^ n))
    (hx : σ (algebraMap (RatFunc (Fb l)) F RatFunc.X) = algebraMap (RatFunc (Fb l)) F RatFunc.X)
    (τ : Equiv.Perm (Place (Fb l) F))
    (hτ : ∀ (V : Place (Fb l) F) (y : F), ord (τ V) (σ y) = ord V y) :
    ∀ V : Place (Fb l) F, ∃ m : ℕ, 1 ≤ m ∧ (τ ^ m) V = V := by
  intro V
  by_cases h : ord V (algebraMap (RatFunc (Fb l)) F RatFunc.X) = 0
  swap
  · exact place_periodic_of_ord_ne_zero hτ le_rfl (ringEquiv_pow_apply_eq_self₂ hx 1) h
  obtain ⟨a, ha⟩ := exists_one_le_ord_sub_algebraMap V C.trans_X h
  obtain ⟨s, hs, h1⟩ := const_per l n a
  exact place_periodic_of_ord_ne_zero hτ hs (by rw [pow_apply_sub_algebraMap hσ hx, h1]) (by omega :
    ord V (algebraMap (RatFunc (Fb l)) F RatFunc.X - algebraMap (Fb l) F a) ≠ 0)
end
end AbsoluteGrothendieck.ClassGroupPTorsion
