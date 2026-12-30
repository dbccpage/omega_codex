import Mathlib

namespace ArthurParameters.Ambient.Zip

open Finset Matrix

theorem exists_stationary {Y : Type} [Fintype Y] [Nonempty Y] (A : Y → Y → ℕ) :
    ∃ v : Y → ℕ, (∃ y, 0 < v y) ∧ ∀ y, (∑ z, A y z) * v y = ∑ x, v x * A x y := by
  classical
  let M : Matrix Y Y ℤ := .of fun x y => (if x = y then ∑ z, (A x z : ℤ) else 0) - A x y
  obtain ⟨v, n, e⟩ := exists_vecMul_eq_zero_iff.2 (exists_mulVec_eq_zero_iff (M := M).1 ⟨1, one_ne_zero, by ext; simp [M, mulVec, dotProduct]⟩)
  refine ⟨fun y => (v y).natAbs, by simpa [funext_iff] using n, fun y => ?_⟩
  refine (sum_eq_sum_iff_of_le (f := fun y => (∑ z, A y z) * (v y).natAbs) (g := fun y => ∑ x, (v x).natAbs * A x y) fun y _ => ?_).1 ?_ y (mem_univ _)
  · have : ((∑ z, A y z : ℕ) : ℤ) * v y = ∑ x, v x * A x y := by
      rw [mul_comm]; simpa [M, vecMul, dotProduct, mul_sub, sub_eq_zero] using congr($e y)
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congr(Int.natAbs $this).trans_le (Int.natAbs_sum_le _ _)
  · rw [sum_comm]; simp only [← mul_sum]; simp only [mul_comm]

structure Machine (X : Type) (q : Bool → ℕ) where
  Q : Type
  [fintype : Fintype Q]
  start : Q
  next : Bool → Q → Q
  induction {P : Q → Prop} : P start → (∀ b s, P s → P (next b s)) → ∀ s, P s
  run : X → (Bool → X → X) → Q → X
  run_start (x δ) : run x δ start = x
  run_next (x δ b s) : run x δ (next b s) = δ b (run x δ s)
  w : Bool → Q → ℕ
  w_pos (l s) : 0 < w l s
  W : ℕ
  W_eq (l) : q l * ∑ s, w l s = W
  balance {G : Type} [CommMonoid G] (l : Bool) {α : Q → G} : α start = 1 →
    ∏ s, α s ^ (q (!l) * w (!l) s) = ∏ s, (∏ b, α (next b s)) ^ w l s

attribute [instance] Machine.fintype

theorem nonempty_machine (X : Type) [Finite X] {q : Bool → ℕ} (h : ∀ l, 2 < q l) : Nonempty (Machine X q) := by
  classical
  let Q := Set.range fun (u : List Bool) (x : X) (δ : Bool → X → X) => u.foldr δ x
  have : Fintype Q := .ofFinite _
  let start : Q := ⟨_, [], rfl⟩
  let next (b : Bool) (s : Q) : Q := ⟨fun x δ => δ b (s.1 x δ), by obtain ⟨_, u, rfl⟩ := s; exact ⟨b :: u, rfl⟩⟩
  have ind {P : Q → Prop} (a : P start) (b : ∀ b s, P s → P (next b s)) (s) : P s := by
    obtain ⟨_, u, rfl⟩ := s
    induction u with
    | nil => exact a
    | cons c u ih => exact b c _ ih
  let B (l : Bool) (t s : Q) : ℕ := (∑ b, if s = next b t then 1 else 0) + if s = start then q l - 2 else 0
  have sum (l t) : ∑ s, B l t s = q l := by have := h l; simp [B, sum_add_distrib, -sum_boole]; omega
  have : Nonempty Q := ⟨start⟩
  obtain ⟨v, ⟨y, n⟩, e⟩ := exists_stationary fun x y : Bool × Q => if y.1 = x.1 then 0 else B x.1 x.2 y.2
  have key (l s) : q (!l) * v (!l, s) = ∑ t, v (l, t) * B l t s := by
    have := e (!l, s)
    cases l <;> simpa [Fintype.sum_prod_type, sum] using this
  have pos {l t s} (a : 0 < v (l, t)) (b : 0 < B l t s) : 0 < v (!l, s) :=
    Nat.pos_of_mul_pos_left (key l s ▸ sum_pos' (by simp) ⟨t, mem_univ _, mul_pos a b⟩)
  have reset {l t} (a : 0 < v (l, t)) : 0 < v (!l, start) := pos a (by simp [B, h])
  refine ⟨Q, start, next, ind, fun x δ s => s.1 x δ, fun _ _ => rfl, fun _ _ _ _ => rfl, fun l s => v (l, s), fun l s => ?_,
    q true * ∑ s, v (true, s), fun l => ?_, fun l α one => ?_⟩
  · refine ind (P := fun s => ∀ l, 0 < v (l, s)) (fun l => ?_) (fun b s ih l => ?_) s l
    · obtain rfl | rfl := Bool.eq_or_eq_not l (!y.1); exacts [reset n, reset (reset n)]
    · simpa using pos (s := next b s) (ih (!l)) (by cases b <;> simp [B, -sum_boole])
  · cases l
    · rw [mul_sum]; refine (sum_congr rfl fun s _ => key true s).trans ?_
      rw [sum_comm]; simp only [← mul_sum, sum, ← sum_mul]; exact mul_comm ..
    · rfl
  · simp only [key, ← prod_pow_eq_pow_sum]
    rw [prod_comm]; refine prod_congr rfl fun t _ => ?_
    simp only [pow_mul', prod_pow]; congr 1
    simp only [B, Fintype.sum_bool, pow_add, prod_mul_distrib]; simp [one]

end ArthurParameters.Ambient.Zip
