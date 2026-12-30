import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.KostantCasimirIdentity
open Finset

variable {R : Type} [Ring R] {a b : ℕ}

def FX (e i : Fin a → Fin b → R) (x x' : Fin a) : R := -∑ y, e x' y * i x y

def CliffordPartSecondLevi (e i : Fin a → Fin b → R) (y y' : Fin b) : R := ∑ x, e x y * i x y'

def NN (e i : Fin a → Fin b → R) : R := ∑ x, ∑ y, e x y * i x y

theorem four (e i : Fin a → Fin b → R)
    (hei : ∀ x y x' y', e x y * i x' y' + i x' y' * e x y = if x = x' ∧ y = y' then 1 else 0)
    (p r q s : Fin a) (p' r' q' s' : Fin b) :
    e p p' * i q q' * (e r r' * i s s') =
      (if r = q ∧ r' = q' then e p p' * i s s' else 0) - e p p' * e r r' * (i q q' * i s s') := by
  have h : i q q' * e r r' = (if r = q ∧ r' = q' then 1 else 0) - e r r' * i q q' :=
    eq_sub_of_add_eq' (hei r r' q q')
  calc e p p' * i q q' * (e r r' * i s s') = e p p' * (i q q' * e r r') * i s s' := by
        simp only [mul_assoc]
    _ = _ := by
        rw [h, mul_sub, sub_mul]
        split_ifs <;> simp [mul_assoc]

theorem cliffordPart_casimir_eq_zero (e i : Fin a → Fin b → R)
    (hei : ∀ x y x' y', e x y * i x' y' + i x' y' * e x y = if x = x' ∧ y = y' then 1 else 0)
    (hii : ∀ x y x' y', i x y * i x' y' = -(i x' y' * i x y)) :
    (∑ x, ∑ x', FX e i x x' * FX e i x' x) + (∑ y, ∑ y', CliffordPartSecondLevi e i y y' * CliffordPartSecondLevi e i y' y)
      + (∑ x, ∑ y, (FX e i x x - CliffordPartSecondLevi e i y y)) = 0 := by
  set Q : R := ∑ x, ∑ x', ∑ y, ∑ y', e x y * e x' y' * (i x y' * i x' y) with hQ
  have h1 : (∑ x, ∑ x', FX e i x x' * FX e i x' x) = a • NN e i + Q := by
    have e1 : ∀ x x', FX e i x x' * FX e i x' x =
        ∑ y, ∑ y', e x' y * i x y * (e x y' * i x' y') := by
      intro x x'
      simp only [FX, neg_mul_neg, Finset.sum_mul, Finset.mul_sum]
      first | rfl | exact Finset.sum_comm
    have e2 : ∀ x x', FX e i x x' * FX e i x' x =
        (∑ y, e x' y * i x' y) + ∑ y, ∑ y', e x' y * e x y' * (i x' y' * i x y) := by
      intro x x'
      rw [e1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [four e i hei, hii x y x' _, mul_neg, sub_neg_eq_add, Finset.sum_add_distrib]
      simp
    simp only [e2, Finset.sum_add_distrib]
    congr 1
    · simp [NN]
    · rw [Finset.sum_comm, hQ]
  have h2 : (∑ y, ∑ y', CliffordPartSecondLevi e i y y' * CliffordPartSecondLevi e i y' y) = b • NN e i - Q := by
    have e2 : ∀ y y', CliffordPartSecondLevi e i y y' * CliffordPartSecondLevi e i y' y =
        (∑ x, e x y * i x y) - ∑ x, ∑ x', e x y * e x' y' * (i x y' * i x' y) := by
      intro y y'
      simp only [CliffordPartSecondLevi, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [four e i hei, Finset.sum_sub_distrib]
      simp
    simp only [e2, Finset.sum_sub_distrib]
    congr 1
    · simp only [NN, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum]
      rw [Finset.sum_comm]
    · rw [hQ]
      calc (∑ y, ∑ y', ∑ x, ∑ x', e x y * e x' y' * (i x y' * i x' y))
          = ∑ y, ∑ x, ∑ x', ∑ y', e x y * e x' y' * (i x y' * i x' y) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  have h3 : (∑ x, ∑ y, (FX e i x x - CliffordPartSecondLevi e i y y)) = -(b • NN e i) - a • NN e i := by
    simp only [Finset.sum_sub_distrib, FX, CliffordPartSecondLevi, NN, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.smul_sum, Finset.sum_neg_distrib, smul_neg]
    rw [Finset.sum_comm (f := fun y x => e x y * i x y)]
  rw [h1, h2, h3]
  abel

theorem sq_part {m : ℕ} (B F : Fin m → Fin m → R) (hc : ∀ k l k' l', Commute (B k l) (F k' l')) :
    (∑ k, ∑ l, (B k l + F k l) * (B l k + F l k)) =
      (∑ k, ∑ l, B k l * B l k) + 2 • (∑ k, ∑ l, F l k * B k l) + ∑ k, ∑ l, F k l * F l k := by
  have h : ∀ k l, (B k l + F k l) * (B l k + F l k) =
      B k l * B l k + F l k * B k l + (F k l * B l k + F k l * F l k) := by
    intro k l
    rw [add_mul, mul_add, mul_add, (hc k l l k).eq]
  simp only [h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k l => F k l * B l k)]
  abel

theorem ident (A : Fin (a + b) → Fin (a + b) → R) (e i : Fin a → Fin b → R)
    (hA : ∀ k l m p, A k l * A m p - A m p * A k l = (if l = m then A k p else 0) - (if p = k then A m l else 0))
    (hei : ∀ x y x' y', e x y * i x' y' + i x' y' * e x y = if x = x' ∧ y = y' then 1 else 0)
    (hii : ∀ x y x' y', i x y * i x' y' = -(i x' y' * i x y))
    (hAe : ∀ k l x y, Commute (A k l) (e x y)) (hAi : ∀ k l x y, Commute (A k l) (i x y)) :
    2 • ((∑ x : Fin a, ∑ y : Fin b, A (Fin.natAdd a y) (Fin.castAdd b x) * A (Fin.castAdd b x) (Fin.natAdd a y))
      + ∑ x : Fin a, ∑ y : Fin b, ∑ x' : Fin a, ∑ y' : Fin b, e x y * (i x' y' *
          (A (Fin.castAdd b x) (Fin.natAdd a y) * A (Fin.natAdd a y') (Fin.castAdd b x') -
            A (Fin.natAdd a y') (Fin.castAdd b x') * A (Fin.castAdd b x) (Fin.natAdd a y)))) =
    (∑ k, ∑ l, A k l * A l k) -
      ((∑ x : Fin a, ∑ x' : Fin a, (A (Fin.castAdd b x) (Fin.castAdd b x') + FX e i x x') *
          (A (Fin.castAdd b x') (Fin.castAdd b x) + FX e i x' x)) +
        (∑ y : Fin b, ∑ y' : Fin b, (A (Fin.natAdd a y) (Fin.natAdd a y') + CliffordPartSecondLevi e i y y') *
          (A (Fin.natAdd a y') (Fin.natAdd a y) + CliffordPartSecondLevi e i y' y)) +
        ∑ x : Fin a, ∑ y : Fin b, ((A (Fin.castAdd b x) (Fin.castAdd b x) + FX e i x x) -
          (A (Fin.natAdd a y) (Fin.natAdd a y) + CliffordPartSecondLevi e i y y))) := by
  set u : Fin a → Fin (a + b) := Fin.castAdd b with hu
  set v : Fin b → Fin (a + b) := Fin.natAdd a with hv
  have huv : ∀ x y, u x ≠ v y := by
    intro x y h
    have := congrArg Fin.val h
    simp [hu, hv] at this
    omega
  have hu1 : ∀ x x', u x = u x' ↔ x = x' := by intro x x'; simp [hu]
  have hv1 : ∀ y y', v y = v y' ↔ y = y' := by intro y y'; simp [hv]
  have hPQ : ∀ x y x' y', A (u x) (v y) * A (v y') (u x') - A (v y') (u x') * A (u x) (v y) =
      (if y = y' then A (u x) (u x') else 0) - (if x' = x then A (v y') (v y) else 0) := by
    intro x y x' y'
    rw [hA]
    simp only [hu1, hv1]
  have hT : (∑ x, ∑ y, ∑ x', ∑ y', e x y * (i x' y' *
      (A (u x) (v y) * A (v y') (u x') - A (v y') (u x') * A (u x) (v y)))) =
      -(∑ x, ∑ x', FX e i x' x * A (u x) (u x')) - ∑ y, ∑ y', CliffordPartSecondLevi e i y' y * A (v y) (v y') := by
    have hterm : ∀ x y x' y', e x y * (i x' y' *
        (A (u x) (v y) * A (v y') (u x') - A (v y') (u x') * A (u x) (v y))) =
        (if y = y' then e x y * i x' y' * A (u x) (u x') else 0) -
          (if x' = x then e x y * i x' y' * A (v y') (v y) else 0) := by
      intro x y x' y'
      rw [hPQ, ← mul_assoc, mul_sub, mul_ite, mul_ite, mul_zero]
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    congr 1
    · simp only [FX, neg_mul, Finset.sum_neg_distrib, neg_neg, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    · have h4 : ∀ x y, (∑ x', ∑ y', if x' = x then e x y * i x' y' * A (v y') (v y) else 0) =
          ∑ y', e x y * i x y' * A (v y') (v y) := by
        intro x y
        rw [Finset.sum_comm]
        simp
      simp only [h4, CliffordPartSecondLevi, Finset.sum_mul]
      calc (∑ x, ∑ y, ∑ y', e x y * i x y' * A (v y') (v y))
          = ∑ y, ∑ y', ∑ x, e x y * i x y' * A (v y') (v y) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
  have hC : (∑ k, ∑ l, A k l * A l k) = (∑ x, ∑ x', A (u x) (u x') * A (u x') (u x)) +
      (∑ y, ∑ y', A (v y) (v y') * A (v y') (v y)) + 2 • (∑ x, ∑ y, A (v y) (u x) * A (u x) (v y)) +
      ∑ x, ∑ y, (A (u x) (u x) - A (v y) (v y)) := by
    have hd : ∀ x y, A (u x) (v y) * A (v y) (u x) =
        A (v y) (u x) * A (u x) (v y) + (A (u x) (u x) - A (v y) (v y)) := by
      intro x y
      have := hPQ x y x y
      simp only [if_true] at this
      rw [← this]
      abel
    simp only [Fin.sum_univ_add, Finset.sum_add_distrib, ← hu, ← hv, hd]
    rw [Finset.sum_comm (f := fun y x => A (v y) (u x) * A (u x) (v y))]
    abel
  have cx : ∀ k l k' l', Commute (A k l) (FX e i k' l') := fun k l k' l' =>
    (Commute.sum_right _ _ _ fun y _ => (hAe _ _ _ _).mul_right (hAi _ _ _ _)).neg_right
  have cy : ∀ k l k' l', Commute (A k l) (CliffordPartSecondLevi e i k' l') := fun k l k' l' =>
    Commute.sum_right _ _ _ fun y _ => (hAe _ _ _ _).mul_right (hAi _ _ _ _)
  have hL : (∑ x, ∑ y, ((A (u x) (u x) + FX e i x x) - (A (v y) (v y) + CliffordPartSecondLevi e i y y))) =
      (∑ x, ∑ y, (A (u x) (u x) - A (v y) (v y))) + ∑ x, ∑ y, (FX e i x x - CliffordPartSecondLevi e i y y) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by abel
  have hF := eq_neg_of_add_eq_zero_right (cliffordPart_casimir_eq_zero e i hei hii)
  rw [sq_part (fun x x' => A (u x) (u x')) (FX e i) (fun k l => cx (u k) (u l)),
    sq_part (fun y y' => A (v y) (v y')) (CliffordPartSecondLevi e i) (fun k l => cy (v k) (v l)), hL, hT, hC, hF]
  abel

end ArtinAllFieldsLemmas.KostantCasimirIdentity
