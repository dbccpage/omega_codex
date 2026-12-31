import Mathlib

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.TensorInducedFreeResolution

open Finset

variable {k : ℕ}

def positionSign (w : Fin k → ℕ) (q : Fin k) : ℤ := ∏ p, if p < q then (-1) ^ w p else 1

def koszulSign₄ (σ : Equiv.Perm (Fin k)) (w : Fin k → ℕ) : ℤ :=
  ∏ p, ∏ q, if q < p ∧ σ p < σ q then (-1) ^ (w p * w q) else 1

theorem neg_one_pow_mul_self₂ (n : ℕ) : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by
  rw [← mul_pow]
  simp

theorem neg_one_pow_eq_one_or_neg_one (n : ℕ) : ((-1 : ℤ) ^ n) = 1 ∨ ((-1 : ℤ) ^ n) = -1 := neg_one_pow_eq_or ℤ n

theorem positionSign_mul_self (w : Fin k → ℕ) (q : Fin k) : positionSign w q * positionSign w q = 1 := by
  unfold positionSign
  rw [← prod_mul_distrib]
  refine prod_eq_one fun p _ => ?_
  split_ifs
  · exact neg_one_pow_mul_self₂ _
  · simp

theorem prod_eq_one_or_neg_one {ι : Type} (s : Finset ι) (f : ι → ℤ) (h : ∀ i ∈ s, f i = 1 ∨ f i = -1) :
    (∏ i ∈ s, f i) = 1 ∨ (∏ i ∈ s, f i) = -1 :=
  Finset.prod_induction f (fun z => z = 1 ∨ z = -1)
    (fun a b ha hb => by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp)
    (Or.inl rfl) h

theorem koszulSign_eq_one_or_neg_one (σ : Equiv.Perm (Fin k)) (w : Fin k → ℕ) : koszulSign₄ σ w = 1 ∨ koszulSign₄ σ w = -1 := by
  refine prod_eq_one_or_neg_one _ _ fun p _ => prod_eq_one_or_neg_one _ _ fun q _ => ?_
  split_ifs
  · exact neg_one_pow_eq_one_or_neg_one _
  · exact Or.inl rfl

theorem koszulSign_mul_self₂ (σ : Equiv.Perm (Fin k)) (w : Fin k → ℕ) : koszulSign₄ σ w * koszulSign₄ σ w = 1 := by
  rcases koszulSign_eq_one_or_neg_one σ w with h | h <;> rw [h] <;> rfl

theorem koszulSign_one (w : Fin k → ℕ) : koszulSign₄ 1 w = 1 := by
  refine prod_eq_one fun p _ => prod_eq_one fun q _ => ?_
  rw [if_neg]
  intro h
  exact lt_asymm h.1 h.2

theorem koszulSign_of_weight_zero (σ : Equiv.Perm (Fin k)) (w : Fin k → ℕ) (h : ∀ q, w q = 0) : koszulSign₄ σ w = 1 := by
  refine prod_eq_one fun p _ => prod_eq_one fun q _ => ?_
  simp [h]

theorem prod_pairs (G : Fin k → Fin k → ℤ) (h : ∀ p, G p p = 1) :
    (∏ p, ∏ q, G p q) = ∏ p, ∏ q, if q < p then G p q * G q p else 1 := by
  have e : ∀ p q, G p q = (if q < p then G p q else 1) * (if p < q then G p q else 1) := by
    intro p q
    rcases lt_trichotomy p q with hl | rfl | hl
    · simp [hl, not_lt.2 hl.le]
    · simp [h p]
    · simp [hl, not_lt.2 hl.le]
  calc (∏ p, ∏ q, G p q)
      = (∏ p, ∏ q, if q < p then G p q else 1) * ∏ p, ∏ q, if p < q then G p q else 1 := by
        simp only [← prod_mul_distrib, ← e]
    _ = (∏ p, ∏ q, if q < p then G p q else 1) * ∏ p, ∏ q, if q < p then G q p else 1 := by
        congr 1
        exact prod_comm
    _ = _ := by
        simp only [← prod_mul_distrib]
        refine prod_congr rfl fun p _ => prod_congr rfl fun q _ => ?_
        split_ifs <;> simp

theorem koszulSign_mul (σ τ : Equiv.Perm (Fin k)) (w : Fin k → ℕ) :
    koszulSign₄ (σ * τ) w = koszulSign₄ σ (w ∘ τ.symm) * koszulSign₄ τ w := by
  have h1 : koszulSign₄ σ (w ∘ τ.symm) =
      ∏ p, ∏ q, if τ q < τ p ∧ σ (τ p) < σ (τ q) then (-1) ^ (w p * w q) else 1 := by
    unfold koszulSign₄
    rw [← Equiv.prod_comp τ]
    refine prod_congr rfl fun p _ => ?_
    rw [← Equiv.prod_comp τ]
    simp
  rw [h1, prod_pairs _ (fun p => by simp)]
  unfold koszulSign₄
  simp only [← prod_mul_distrib]
  refine prod_congr rfl fun p _ => prod_congr rfl fun q _ => ?_
  by_cases hqp : q < p
  · have hne : p ≠ q := hqp.ne'
    have h2 : τ p ≠ τ q := fun h => hne (τ.injective h)
    have h3 : σ (τ p) ≠ σ (τ q) := fun h => h2 (σ.injective h)
    rw [mul_comm (w q) (w p)]
    rcases lt_or_gt_of_ne h2 with a | a <;> rcases lt_or_gt_of_ne h3 with b | b <;>
      simp [hqp, a, b, not_lt.2 a.le, not_lt.2 b.le, Equiv.Perm.mul_apply, neg_one_pow_mul_self₂]
  · simp [hqp]

theorem positionSign_perm (σ : Equiv.Perm (Fin k)) (w : Fin k → ℕ) (q : Fin k) :
    positionSign (w ∘ σ.symm) (σ q) = ∏ p, if σ p < σ q then (-1) ^ w p else 1 := by
  unfold positionSign
  rw [← Equiv.prod_comp σ]
  simp

theorem koszulSign_succ (σ : Equiv.Perm (Fin k)) (w w' : Fin k → ℕ) (q : Fin k)
    (hw : ∀ p, p ≠ q → w' p = w p) (hq : w' q + 1 = w q) :
    koszulSign₄ σ w = positionSign w q * positionSign (w ∘ σ.symm) (σ q) * koszulSign₄ σ w' := by
  let A : Fin k → ℤ := fun r => if r < q ∧ σ q < σ r then (-1) ^ w r else 1
  let B : Fin k → ℤ := fun p => if q < p ∧ σ p < σ q then (-1) ^ w p else 1
  have e : ∀ p r, (if r < p ∧ σ p < σ r then ((-1 : ℤ)) ^ (w p * w r) else 1) =
      (if r < p ∧ σ p < σ r then ((-1 : ℤ)) ^ (w' p * w' r) else 1) *
        ((if p = q then A r else 1) * (if r = q then B p else 1)) := by
    intro p r
    by_cases h : r < p ∧ σ p < σ r
    · rw [if_pos h, if_pos h]
      by_cases hp : p = q
      · subst hp
        have hr : r ≠ p := h.1.ne
        simp only [A, if_pos h, if_neg hr, if_true]
        rw [← hq, hw r hr, Nat.add_mul, one_mul, pow_add, mul_one]
      · by_cases hr : r = q
        · subst hr
          simp only [B, if_pos h, if_neg hp, if_true]
          rw [← hq, hw p hp, Nat.mul_add, mul_one, pow_add, one_mul]
        · simp [if_neg hp, if_neg hr, hw p hp, hw r hr]
    · rw [if_neg h, if_neg h]
      by_cases hp : p = q
      · subst hp
        by_cases hr : r = p
        · subst hr
          simp [A, B]
        · simp [A, hr, h]
      · by_cases hr : r = q
        · subst hr
          simp [B, hp, h]
        · simp [hp, hr]
  have s1 : (∏ p, ∏ r, if p = q then A r else 1) = ∏ r, A r := by
    rw [prod_comm]
    exact prod_congr rfl fun r _ => by simp
  have s2 : (∏ p, ∏ r, if r = q then B p else 1) = ∏ r, B r :=
    prod_congr rfl fun p _ => by simp
  have s3 : (∏ r, A r) * (∏ r, B r) = positionSign w q * positionSign (w ∘ σ.symm) (σ q) := by
    rw [positionSign_perm]
    unfold positionSign
    simp only [← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    by_cases hp : p = q
    · subst hp
      simp [A, B]
    · have h3 : σ p ≠ σ q := fun h => hp (σ.injective h)
      rcases lt_or_gt_of_ne hp with a | a <;> rcases lt_or_gt_of_ne h3 with b | b <;>
        simp [A, B, a, b, not_lt.2 a.le, not_lt.2 b.le, neg_one_pow_mul_self₂]
  calc koszulSign₄ σ w = (∏ p, ∏ r, if p = q then A r else 1) * (∏ p, ∏ r, if r = q then B p else 1) *
        koszulSign₄ σ w' := by
        unfold koszulSign₄
        simp only [e, prod_mul_distrib]
        ring
    _ = _ := by rw [s1, s2, s3]

end ArtinAllFieldsLemmas.TensorInducedFreeResolution
