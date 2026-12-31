import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.TorsionPoints

noncomputable section

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology

variable {p : ℕ} [Fact p.Prime]

theorem prime_pow_ne_zero (n : ℕ) : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero

instance neZero_prime_pow₂ (n : ℕ) : NeZero (p ^ n) := ⟨prime_pow_ne_zero n⟩

def rootOfUnityChar {n : ℕ} (ζ : ℂ_[p]) (x : ZMod (p ^ n)) : ℂ_[p] := ζ ^ x.val

section

variable {n : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ n))
include hζ

theorem rootOfUnity_pow_mod_prime_pow (m : ℕ) : ζ ^ (m % p ^ n) = ζ ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m (p ^ n), pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

theorem rootOfUnityChar_add (x y : ZMod (p ^ n)) :
    rootOfUnityChar ζ (x + y) = rootOfUnityChar ζ x * rootOfUnityChar ζ y := by
  unfold rootOfUnityChar
  rw [ZMod.val_add, rootOfUnity_pow_mod_prime_pow hζ, pow_add]

theorem rootOfUnityChar_zero : rootOfUnityChar ζ (0 : ZMod (p ^ n)) = 1 := by
  unfold rootOfUnityChar
  rw [ZMod.val_zero, pow_zero]

theorem rootOfUnityChar_pow_val (x y : ZMod (p ^ n)) :
    rootOfUnityChar ζ x ^ y.val = rootOfUnityChar ζ (x * y) := by
  unfold rootOfUnityChar
  rw [ZMod.val_mul, rootOfUnity_pow_mod_prime_pow hζ, pow_mul]

theorem rootOfUnityChar_neg_mul (x : ZMod (p ^ n)) : rootOfUnityChar ζ (-x) * rootOfUnityChar ζ x = 1 := by
  rw [← rootOfUnityChar_add hζ, neg_add_cancel, rootOfUnityChar_zero hζ]

theorem rootOfUnityChar_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod (p ^ n)) :
    rootOfUnityChar ζ (∑ i ∈ s, f i) = ∏ i ∈ s, rootOfUnityChar ζ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, rootOfUnityChar_zero hζ]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.prod_insert hb, rootOfUnityChar_add hζ, ih]

theorem rootOfUnityChar_ne_one {x : ZMod (p ^ n)} (hx : x ≠ 0) : rootOfUnityChar ζ x ≠ 1 :=
  hζ.pow_ne_one_of_pos_of_lt (ZMod.val_ne_zero x |>.2 hx) (ZMod.val_lt x)

theorem rootOfUnityChar_pow_N (x : ZMod (p ^ n)) : rootOfUnityChar ζ x ^ (p ^ n) = 1 := by
  unfold rootOfUnityChar
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

theorem sum_rootOfUnityChar_mul (a : ZMod (p ^ n)) :
    ∑ x : ZMod (p ^ n), rootOfUnityChar ζ (a * x) = if a = 0 then ((p ^ n : ℕ) : ℂ_[p]) else 0 := by
  split_ifs with ha
  · subst ha
    simp only [zero_mul, rootOfUnityChar_zero hζ, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · set S := ∑ x : ZMod (p ^ n), rootOfUnityChar ζ (a * x) with hS
    have h1 : rootOfUnityChar ζ a * S = S := by
      rw [hS, Finset.mul_sum]
      have := Fintype.sum_equiv (Equiv.addRight (1 : ZMod (p ^ n)))
        (fun x => rootOfUnityChar ζ (a * (x + 1))) (fun x => rootOfUnityChar ζ (a * x)) (fun x => rfl)
      rw [← this]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_add, mul_one, add_comm, rootOfUnityChar_add hζ]
    have h2 : (rootOfUnityChar ζ a - 1) * S = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd (sub_eq_zero.1 h) (rootOfUnityChar_ne_one hζ ha)
    · exact h

theorem sum_rootOfUnityChar_dotProduct {h : ℕ} (a : Fin h → ZMod (p ^ n)) :
    ∑ k : Fin h → ZMod (p ^ n), rootOfUnityChar ζ (a ⬝ᵥ k) =
      if a = 0 then ((p ^ n : ℕ) : ℂ_[p]) ^ h else 0 := by
  classical
  have e1 : ∀ k : Fin h → ZMod (p ^ n), rootOfUnityChar ζ (a ⬝ᵥ k) = ∏ i, rootOfUnityChar ζ (a i * k i) :=
    fun k => by rw [dotProduct, rootOfUnityChar_sum hζ]
  simp only [e1]
  rw [← Fintype.prod_sum (fun i x => rootOfUnityChar ζ (a i * x))]
  simp only [sum_rootOfUnityChar_mul hζ]
  split_ifs with ha
  · subst ha
    simp
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact ha (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi])

theorem natCast_prime_pow_pow_ne_zero (h : ℕ) : (((p ^ n : ℕ) : ℂ_[p]) ^ h) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (prime_pow_ne_zero n))

end

def discreteFourierCoeff {h n : ℕ} (ζ : ℂ_[p]) (V : (Fin h → ZMod (p ^ n)) → ℂ_[p])
    (a : Fin h → ZMod (p ^ n)) : ℂ_[p] :=
  (((p ^ n : ℕ) : ℂ_[p]) ^ h)⁻¹ * ∑ k, V k * rootOfUnityChar ζ (-(a ⬝ᵥ k))

section

variable {h n : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ n))
include hζ

theorem discreteFourierCoeff_of (d : (Fin h → ZMod (p ^ n)) → ℂ_[p]) (a : Fin h → ZMod (p ^ n)) :
    discreteFourierCoeff ζ (fun k => ∑ b, d b * rootOfUnityChar ζ (b ⬝ᵥ k)) a = d a := by
  classical
  unfold discreteFourierCoeff
  have e1 : ∀ k : Fin h → ZMod (p ^ n), (∑ b, d b * rootOfUnityChar ζ (b ⬝ᵥ k)) *
      rootOfUnityChar ζ (-(a ⬝ᵥ k)) = ∑ b, d b * rootOfUnityChar ζ ((b - a) ⬝ᵥ k) := fun k => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc, ← rootOfUnityChar_add hζ, sub_dotProduct, sub_eq_add_neg]
  simp only [e1]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_rootOfUnityChar_dotProduct hζ, sub_eq_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ _), mul_comm (d a),
    ← mul_assoc, inv_mul_cancel₀ (natCast_prime_pow_pow_ne_zero hζ h), one_mul]

theorem discreteFourierCoeff_inv (V : (Fin h → ZMod (p ^ n)) → ℂ_[p]) (k : Fin h → ZMod (p ^ n)) :
    V k = ∑ a, discreteFourierCoeff ζ V a * rootOfUnityChar ζ (a ⬝ᵥ k) := by
  classical
  unfold discreteFourierCoeff
  have e1 : ∀ a : Fin h → ZMod (p ^ n), (((p ^ n : ℕ) : ℂ_[p]) ^ h)⁻¹ *
      (∑ k', V k' * rootOfUnityChar ζ (-(a ⬝ᵥ k'))) * rootOfUnityChar ζ (a ⬝ᵥ k) =
      (((p ^ n : ℕ) : ℂ_[p]) ^ h)⁻¹ * ∑ k', V k' * rootOfUnityChar ζ ((k - k') ⬝ᵥ a) := fun a => by
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [mul_assoc, ← rootOfUnityChar_add hζ, sub_dotProduct, dotProduct_comm k a, dotProduct_comm k' a]
    congr 2
    ring
  simp only [e1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_rootOfUnityChar_dotProduct hζ, sub_eq_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ k, if_pos (Finset.mem_univ _), mul_comm (V k),
    ← mul_assoc, inv_mul_cancel₀ (natCast_prime_pow_pow_ne_zero hζ h), one_mul]

theorem discreteFourierCoeff_ext {V W : (Fin h → ZMod (p ^ n)) → ℂ_[p]}
    (hVW : ∀ a, discreteFourierCoeff ζ V a = discreteFourierCoeff ζ W a) : V = W := by
  funext k
  rw [discreteFourierCoeff_inv hζ V k, discreteFourierCoeff_inv hζ W k]
  simp only [hVW]

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
