import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Differentials.EulerOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.ComponentAtMovingPoint

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open PowerSeries
section
variable {k : Type} [Field k]
theorem f1_ps (a : LaurentSeries k) (h : ∀ n < 0, a.coeff n = 0) : a = HahnSeries.ofPowerSeries ℤ k (mk fun n => a.coeff n) := by
  ext n
  rw [PowerSeries.coeff_coe]
  split_ifs with c
  · exact h n c
  · rw [coeff_mk, Int.natAbs_of_nonneg (not_lt.1 c)]
theorem f1_c0 (a b : LaurentSeries k) (ha : ∀ n < 0, a.coeff n = 0) (hb : ∀ n < 0, b.coeff n = 0) : (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := by
  obtain ⟨A, rfl⟩ : ∃ A, a = HahnSeries.ofPowerSeries ℤ k A := ⟨_, f1_ps a ha⟩
  obtain ⟨B, rfl⟩ : ∃ B, b = HahnSeries.ofPowerSeries ℤ k B := ⟨_, f1_ps b hb⟩
  have c : ∀ f : k⟦X⟧, (HahnSeries.ofPowerSeries ℤ k f).coeff 0 = constantCoeff f := fun f => by
    rw [PowerSeries.coeff_coe]; simp
  rw [← map_mul, c, c, c, map_mul]
variable {F : Type} [Field F] [Algebra k F]
def f1_ev (θ : F →ₐ[k] LaurentSeries k) (O : Subalgebra k F) (h : ∀ f ∈ O, ∀ n < 0, (θ f).coeff n = 0) : O →ₐ[k] k where
  toFun f := (θ f.1).coeff 0
  map_one' := by simp
  map_mul' a b := by simpa using f1_c0 _ _ (h _ a.2) (h _ b.2)
  map_zero' := by simp
  map_add' a b := by simp
  commutes' c := by
    change (θ (algebraMap k F c)).coeff 0 = c
    rw [AlgHom.commutes, algebraMap_laurentSeries_eq_single₂, HahnSeries.coeff_single_same]
variable (d : Derivation k F F)
theorem exists_iterate_mul_derivation_eq_sum (u : F) (s : ℕ) : ∃ γ : ℕ → F, ∀ y, (fun y => u * d y)^[s] y = ∑ l ∈ Finset.range (s + 1), γ l * d^[l] y := by
  induction s with
  | zero => exact ⟨fun _ => 1, fun y => by simp⟩
  | succ s ih =>
    obtain ⟨γ, h⟩ := ih
    refine ⟨fun l => (if l < s + 1 then u * d (γ l) else 0) + (if l = 0 then 0 else u * γ (l - 1)), fun y => ?_⟩
    have e1 : ∑ l ∈ Finset.range (s + 1 + 1), (if l < s + 1 then u * d (γ l) else 0) * d^[l] y = ∑ l ∈ Finset.range (s + 1), u * d (γ l) * d^[l] y := by
      rw [Finset.sum_range_succ, if_neg (lt_irrefl _), zero_mul, add_zero]
      exact Finset.sum_congr rfl fun l hl => by rw [if_pos (Finset.mem_range.1 hl)]
    have e2 : ∑ l ∈ Finset.range (s + 1 + 1), (if l = 0 then 0 else u * γ (l - 1)) * d^[l] y = ∑ l ∈ Finset.range (s + 1), u * γ l * d^[l + 1] y := by
      rw [Finset.sum_range_succ']; simp
    simp only [add_mul, Finset.sum_add_distrib]
    rw [e1, e2, ← Finset.sum_add_distrib, Function.iterate_succ_apply', h, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, Function.iterate_succ_apply']
    simp only [smul_eq_mul]
    ring
variable (θ : F →ₐ[k] LaurentSeries k) (hd : ∀ a j, (θ (d a)).coeff j = (j + 1) * (θ a).coeff (j + 1))
include hd
theorem coeff_zero_iterate_derivation (s : ℕ) (y : F) : (θ (d^[s] y)).coeff 0 = s.factorial * (θ y).coeff s := by
  induction s generalizing y with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply, ih, hd, Nat.factorial_succ]
    push_cast
    ring
variable {u : F} (hu : θ u = HahnSeries.single 1 1)
include hu
theorem coeff_iterate_eulerOperator (s : ℕ) (y : F) (n : ℤ) : (θ ((fun y => u * d y)^[s] y)).coeff n = n ^ s * (θ y).coeff n := by
  induction s generalizing y with
  | zero => simp
  | succ s ih =>
    have := HahnSeries.coeff_single_mul_add (r := (1 : k)) (x := θ (d y)) (a := n - 1) (b := 1)
    rw [sub_add_cancel] at this
    rw [Function.iterate_succ_apply, ih, map_mul, hu, this, hd, one_mul, sub_add_cancel]
    push_cast
    ring
variable {p : ℕ} [Fact p.Prime] [CharP k p]
omit hd hu in
theorem one_sub_intCast_pow_card_sub_one (z : ℤ) : (1 - (z : k) ^ (p - 1)) = if (p : ℤ) ∣ z then 1 else 0 := by
  split_ifs with h
  · rw [(CharP.intCast_eq_zero_iff k p z).2 h, zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt), sub_zero]
  · have n : (z : ZMod p) ≠ 0 := fun e => h ((CharP.intCast_eq_zero_iff (ZMod p) p z).1 e)
    have := congrArg (ZMod.castHom (dvd_refl p) k) (ZMod.pow_card_sub_one_eq_one n)
    rw [map_pow, map_intCast, map_one] at this
    rw [this, sub_self]
theorem exists_eulerOperator_sum_coeff_residue_class (r : ℕ) : ∃ β : ℕ → k, ∀ (y : F) (n : ℤ), (θ (∑ s ∈ Finset.range p, β s • (fun y => u * d y)^[s] y)).coeff n = if (p : ℤ) ∣ n - r then (θ y).coeff n else 0 := by
  have dg : (1 - (Polynomial.X - Polynomial.C (r : k)) ^ (p - 1)).natDegree < p := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
    rw [Polynomial.natDegree_one, Nat.zero_max]
    refine lt_of_le_of_lt Polynomial.natDegree_pow_le ?_
    rw [Polynomial.natDegree_X_sub_C, mul_one]
    exact Nat.sub_lt (Fact.out : p.Prime).pos one_pos
  refine ⟨(1 - (Polynomial.X - Polynomial.C (r : k)) ^ (p - 1)).coeff, fun y n => ?_⟩
  have ev := Polynomial.eval_eq_sum_range' dg (n : k)
  have fe := one_sub_intCast_pow_card_sub_one (k := k) (p := p) (n - r)
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at ev
  push_cast at fe
  rw [map_sum, HahnSeries.coeff_sum]
  rw [Finset.sum_congr rfl fun s _ => show (θ (_ • (fun y => u * d y)^[s] y)).coeff n = _ * (n : k) ^ s * (θ y).coeff n by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, algebraMap_laurentSeries_eq_single₂, ← add_zero n, HahnSeries.coeff_single_mul_add, add_zero, coeff_iterate_eulerOperator d θ hd hu, mul_assoc]]
  rw [← Finset.sum_mul, ← ev, fe, ite_mul, one_mul, zero_mul]
end
section
variable {k : Type} [Field k] {g : ℕ} (i : Fin g)
theorem f1_cs (f : k⟦X⟧) (n : ℕ) : MvPowerSeries.coeff (Finsupp.single i n) (f.subst (MvPowerSeries.X i : MvPowerSeries (Fin g) k)) = coeff n f := by
  rw [PowerSeries.coeff_subst (HasSubst.X i), finsum_eq_single _ n]
  · rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one]
  · intro d hd
    rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial, if_neg fun e => hd (Finsupp.single_injective i e).symm, smul_zero]
theorem substAlgHom_injective : Function.Injective (substAlgHom (R := k) (HasSubst.X i : HasSubst (MvPowerSeries.X i : MvPowerSeries (Fin g) k))) := fun a b e => by
  simp only [coe_substAlgHom] at e
  ext n
  rw [← f1_cs i a, e, f1_cs]
theorem subst_expand_eq_expand_subst {p : ℕ} (hp : p ≠ 0) (A : k⟦X⟧) : (expand p hp A).subst (MvPowerSeries.X i : MvPowerSeries (Fin g) k) = MvPowerSeries.expand p hp (A.subst (MvPowerSeries.X i : MvPowerSeries (Fin g) k)) := by
  rw [expand_apply, subst_comp_subst_apply (HasSubst.X_pow hp) (HasSubst.X i), PowerSeries.expand_subst p hp (HasSubst.X i), MvPowerSeries.expand_X, subst_pow (HasSubst.X i), subst_X (HasSubst.X i)]
theorem single_mul_eq_ofPowerSeries_expand {p : ℕ} (hp : p ≠ 0) (c : ℤ → k) (hc : ∀ n < -(p : ℤ), c n = 0) {r : ℕ} (hr : r < p) (b : LaurentSeries k) (hb : ∀ n, b.coeff n = if (p : ℤ) ∣ n - r then c n else 0) :
    HahnSeries.single (p : ℤ) (1 : k) * b = HahnSeries.ofPowerSeries ℤ k (X ^ r * expand p hp (mk fun j => c (r + p * j - p))) := by
  ext n
  have t := HahnSeries.coeff_single_mul_add (r := (1 : k)) (x := b) (a := n - p) (b := (p : ℤ))
  rw [sub_add_cancel] at t
  have hr' : (r : ℤ) < p := by exact_mod_cast hr
  rw [t, one_mul, hb, PowerSeries.coeff_coe]
  split_ifs with h1 h2 h2
  · exact hc _ (by omega)
  · obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h2)
    obtain ⟨q, hq⟩ := h1
    have q0 : 0 ≤ q + 1 := by
      by_contra h
      have : (p : ℤ) * q ≤ p * (-2) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      have : (0 : ℤ) ≤ N := by positivity
      linarith
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le q0
    have e : N = r + p * j := by
      have : (N : ℤ) = r + p * j := by rw [← hj]; linear_combination hq
      exact_mod_cast this
    rw [Int.natAbs_natCast, coeff_X_pow_mul', if_pos (by omega), e, Nat.add_sub_cancel_left, coeff_expand_mul, coeff_mk, Nat.cast_add, Nat.cast_mul]
  · rfl
  · obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h2)
    rw [Int.natAbs_natCast, coeff_X_pow_mul']
    split_ifs with h3
    · rw [coeff_expand_of_not_dvd]
      rintro ⟨j, hj⟩
      have : (N : ℤ) - r = p * j := by rw [← Nat.cast_sub h3, hj]; push_cast; rfl
      exact h1 ⟨j - 1, by linear_combination this⟩
    · rfl
variable {Q : Type} [Field Q] [Algebra k Q] (κ : MvPowerSeries (Fin g) k →ₐ[k] Q) (hκ : Function.Injective κ)
include hκ in
theorem comp_substAlgHom_X_injective : Function.Injective (κ.comp (substAlgHom (HasSubst.X i))).toRingHom := hκ.comp (substAlgHom_injective i)
def laurentSeriesInVariable : LaurentSeries k →ₐ[k] Q where
  toRingHom := IsFractionRing.lift (K := LaurentSeries k) (comp_substAlgHom_X_injective i κ hκ)
  commutes' c := by
    have t : algebraMap k (LaurentSeries k) c = algebraMap k⟦X⟧ (LaurentSeries k) (algebraMap k k⟦X⟧ c) := by
      rw [algebraMap_laurentSeries_eq_single₂, LaurentSeries.coe_algebraMap]
      simp [← HahnSeries.C_apply]
    exact (congrArg (IsFractionRing.lift (K := LaurentSeries k) (comp_substAlgHom_X_injective i κ hκ)) t).trans ((IsFractionRing.lift_algebraMap (comp_substAlgHom_X_injective i κ hκ) _).trans (AlgHom.commutes _ c))
theorem laurentSeriesInVariable_ofPowerSeries (G : k⟦X⟧) : laurentSeriesInVariable i κ hκ (HahnSeries.ofPowerSeries ℤ k G) = κ (G.subst (MvPowerSeries.X i)) := by
  have t := IsFractionRing.lift_algebraMap (K := LaurentSeries k) (comp_substAlgHom_X_injective i κ hκ) G
  rw [LaurentSeries.coe_algebraMap] at t
  refine t.trans ?_
  change κ (substAlgHom (HasSubst.X i) G) = _
  rw [coe_substAlgHom]
variable {p : ℕ} [Fact p.Prime] [CharP k p] (hp : p ≠ 0) {F : Type} [Field F] [Algebra k F] (d : Derivation k F F) (θ : F →ₐ[k] LaurentSeries k) (hd : ∀ a j, (θ (d a)).coeff j = (j + 1) * (θ a).coeff (j + 1))
  {u : F} (hu : θ u = HahnSeries.single 1 1)
include hd hu
theorem f1_row {m : ℕ} (h : Fin m → F) (hl : ∀ a, ∀ n < -(p : ℤ), (θ (h a)).coeff n = 0) (w : Fin m → Q) (e : ∀ s < p, ∑ a, laurentSeriesInVariable i κ hκ (θ (d^[s] (h a))) * w a = 0) {r : ℕ} (hr : r < p) :
    ∑ a, κ (MvPowerSeries.expand p hp ((mk fun j => (θ (h a)).coeff (r + p * j - p)).subst (MvPowerSeries.X i : MvPowerSeries (Fin g) k))) * w a = 0 := by
  have e1 : ∀ s < p, ∑ a, laurentSeriesInVariable i κ hκ (θ ((fun y => u * d y)^[s] (h a))) * w a = 0 := fun s hs => by
    obtain ⟨γ, hγ⟩ := exists_iterate_mul_derivation_eq_sum d u s
    simp only [hγ, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l hl => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum, e l (by have := Finset.mem_range.1 hl; omega), mul_zero]
  obtain ⟨β, hβ⟩ := exists_eulerOperator_sum_coeff_residue_class (p := p) d θ hd hu r
  have e2 : ∑ a, laurentSeriesInVariable i κ hκ (θ (∑ s ∈ Finset.range p, β s • (fun y => u * d y)^[s] (h a))) * w a = 0 := by
    simp only [Algebra.smul_def, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s hs => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum, e1 s (Finset.mem_range.1 hs), mul_zero]
  have key : ∀ a, κ (MvPowerSeries.X i) ^ r * κ (MvPowerSeries.expand p hp ((mk fun j => (θ (h a)).coeff (r + p * j - p)).subst (MvPowerSeries.X i : MvPowerSeries (Fin g) k))) =
      κ (MvPowerSeries.X i) ^ p * laurentSeriesInVariable i κ hκ (θ (∑ s ∈ Finset.range p, β s • (fun y => u * d y)^[s] (h a))) := fun a => by
    have t := congrArg (laurentSeriesInVariable i κ hκ) (single_mul_eq_ofPowerSeries_expand hp (fun n => (θ (h a)).coeff n) (hl a) hr _ (hβ (h a)))
    rw [map_mul, ← HahnSeries.ofPowerSeries_X_pow, laurentSeriesInVariable_ofPowerSeries, laurentSeriesInVariable_ofPowerSeries, subst_mul (HasSubst.X i), subst_pow (HasSubst.X i), subst_pow (HasSubst.X i), subst_X (HasSubst.X i), subst_expand_eq_expand_subst, map_mul, map_pow, map_pow] at t
    exact t.symm
  have z : κ (MvPowerSeries.X i) ^ r ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff κ hκ).2 fun c => one_ne_zero ((MvPowerSeries.coeff_index_single_self_X (R := k) i).symm.trans (by rw [c, map_zero])))
  refine (mul_eq_zero.1 ?_).resolve_left z
  rw [Finset.mul_sum]
  simp only [← mul_assoc, key]
  simp only [mul_assoc]
  rw [← Finset.mul_sum, e2, mul_zero]
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
