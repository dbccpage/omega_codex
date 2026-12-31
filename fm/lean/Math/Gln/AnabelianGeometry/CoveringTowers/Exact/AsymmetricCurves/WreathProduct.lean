import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Curve

@[ext] structure Wreath (A : Type) where
  label : Fin 3 → A
  perm : Equiv.Perm (Fin 3)

namespace Wreath

variable {A B : Type}

instance instTopologicalSpace : TopologicalSpace (Wreath A) := ⊥

instance instDiscreteTopology : DiscreteTopology (Wreath A) := ⟨rfl⟩

instance instFinite [Finite A] : Finite (Wreath A) :=
  .of_surjective (fun x : (Fin 3 → A) × Equiv.Perm (Fin 3) => ⟨x.1, x.2⟩) fun x => ⟨(x.1, x.2), rfl⟩

variable [Group A] [Group B]

@[simps] instance instMul : Mul (Wreath A) := ⟨fun x y => ⟨fun i => x.label (y.perm i) * y.label i, x.perm * y.perm⟩⟩

@[simps] instance instOne : One (Wreath A) := ⟨⟨fun _ => 1, 1⟩⟩

@[simps] instance instInv : Inv (Wreath A) := ⟨fun x => ⟨fun i => (x.label (x.perm⁻¹ i))⁻¹, x.perm⁻¹⟩⟩

instance instGroup : Group (Wreath A) :=
  .ofLeftAxioms (fun _ _ _ => by ext <;> simp [mul_assoc]) (fun _ => by ext <;> simp) fun _ => by ext <;> simp

def map (φ : A →* B) (c : B) : Wreath A →ₜ* Wreath B :=
  ⟨.mk' (fun x => ⟨fun i => (![c, 1, 1] (x.perm i))⁻¹ * φ (x.label i) * ![c, 1, 1] i, x.perm⟩)
    fun _ _ => by ext <;> simp [mul_assoc], continuous_of_discreteTopology⟩

theorem map_apply (φ : A →* B) (c : B) (x : Wreath A) :
    map φ c x = ⟨fun i => (![c, 1, 1] (x.perm i))⁻¹ * φ (x.label i) * ![c, 1, 1] i, x.perm⟩ := rfl

@[simps] def reflection (k : Fin 3) (a : A) : Wreath A :=
  ⟨fun i => if i = k then 1 else if i = k + 1 then a else a⁻¹, .swap (k + 1) (k + 2)⟩

attribute [local simp] Equiv.swap_apply_def

@[simp] theorem reflection_mul_self_eq_one (k : Fin 3) (a : A) : reflection k a * reflection k a = 1 := by
  ext i <;> fin_cases k <;> fin_cases i <;> simp

theorem conj_reflection (k l : Fin 3) (a b : A) : MulAut.conj (reflection k a) (reflection l b) =
    if l = k then reflection k (a * b⁻¹ * a) else
      if l = k + 1 then reflection (k + 2) (b * a)⁻¹ else reflection (k + 1) (a * b)⁻¹ := by
  ext i <;> fin_cases k <;> fin_cases l <;> fin_cases i <;> simp [mul_assoc]

theorem map_reflection (φ : A →* B) (c : B) (a : A) :
    map φ c (reflection 2 a) = reflection 2 (φ a * c) ∧ map φ c (reflection 0 1) = reflection 0 1 := by
  constructor <;> ext i <;> fin_cases i <;> simp [map_apply]

theorem exists_prod_reflection {A : Type} [CommGroup A] (a : ℕ → A) (g : ℕ) :
    ∃ b, ((List.range (2 * g + 1)).map fun i => reflection 2 (a i)).prod = reflection 2 b := by
  induction g with
  | zero => exact ⟨a 0, by simp⟩
  | succ g ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b * (a (2 * g + 1))⁻¹ * a (2 * g + 1 + 1), ?_⟩
    rw [show 2 * (g + 1) = 2 * g + 1 + 1 from rfl, List.prod_range_succ, List.prod_range_succ, hb]
    ext i <;> fin_cases i <;> simp [mul_comm, mul_left_comm, mul_assoc]

def IsUnramified (x : Wreath A) : Prop := ∀ (k : ℕ) i, (x ^ k).perm i = i → (x ^ k).label i = 1

theorem isUnramified_reflection (l : Fin 3) (a : A) : (reflection l a).IsUnramified := fun k i => by
  rw [pow_eq_pow_mod k ((sq _).trans (reflection_mul_self_eq_one l a))]
  rcases k.mod_two_eq_zero_or_one with h | h <;> fin_cases l <;> fin_cases i <;> simp [h]

theorem isUnramified_rotation (a : A) : (reflection 2 a * reflection 0 1)⁻¹.IsUnramified := fun k i => by
  rw [pow_eq_pow_mod (n := 3) k (by ext i <;> fin_cases i <;> simp [pow_succ])]
  obtain h | h | h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  all_goals fin_cases i <;> simp [h, pow_succ]

theorem IsUnramified.label_eq_one {x y : Wreath A} (h : x.IsUnramified) {k : ℕ} (hy : IsConj (x ^ k) y)
    {i : Fin 3} (hi : y.perm i = i) : y.label i = 1 := by
  obtain ⟨d, rfl⟩ := isConj_iff.1 hy
  have fixed : (x ^ k).perm (d.perm.symm i) = d.perm.symm i := d.perm.eq_symm_apply.2 hi
  simp [fixed, h k _ fixed]

theorem IsUnramified.eq_reflection {x : Wreath A} (h : x.IsUnramified) {k : Fin 3}
    (hx : x.perm = .swap (k + 1) (k + 2)) : x = reflection k (x.label (k + 1)) := by
  have h₁ := h 1 k
  have h₂ := h 2 (k + 1)
  refine Wreath.ext (funext fun i => ?_) hx
  fin_cases k <;> fin_cases i <;> simp_all [sq, mul_eq_one_iff_eq_inv]

end Wreath

open Wreath

variable {A : Type} [Group A]

def pushMove (t : A) (x : ℕ → A) (j i : ℕ) : A :=
  if i < j then MulAut.conj (x j) (MulAut.conj t (x i))
  else if j < i then MulAut.conj t (MulAut.conj (x j) (x i)) else x i

def Transforms (w : List ℕ) (a a' : ℕ → A) : Prop :=
  ∀ i, w.foldl (pushMove (reflection 0 1)) (fun i => reflection 2 (a i)) i = reflection 2 (a' i)

theorem transforms_pair {A : Type} [CommGroup A] (a : ℕ → A) {j : ℕ} (hj : 0 < j) : Transforms [0, j, 0, j] a
    fun i => a i * (if i = 0 ∨ i = j then 1 else if i < j then a 0 / a j else a j / a 0) * (a 0 / a j) ^ 4 := by
  intro i
  obtain rfl | rfl | h | h : i = 0 ∨ i = j ∨ (0 < i ∧ i ≠ 0 ∧ i ≠ j ∧ i < j) ∨
    (0 < i ∧ i ≠ 0 ∧ i ≠ j ∧ ¬ i < j ∧ j < i) := by omega
  all_goals
    simp [-MulAut.conj_apply, pushMove, conj_reflection, *]
    refine congrArg _ (Additive.ofMul.injective ?_)
    simp only [ofMul_mul, ofMul_inv, ofMul_div, ofMul_pow]
    abel

theorem foldl_pushMove {t : A} (ht : t * t = 1) (x : ℕ → A) : [1, 2, 3, 4, 1, 2, 3, 4].foldl (pushMove t) x =
    fun i => MulAut.conj
      (((if 4 < i then t else 1) * (x 1 * x 2 * x 3 * x 4) * (if i = 0 then t else 1)) ^ 2) (x i) := by
  have inv := inv_eq_of_mul_eq_one_left ht
  have cancel (y) : t * (t * y) = y := by rw [← mul_assoc, ht, one_mul]
  have once (x : ℕ → A) : [1, 2, 3, 4].foldl (pushMove t) x =
      fun i => MulAut.conj ((if 4 < i then 1 else t) * (x 1 * x 2 * x 3 * x 4) * (if i = 0 then t else 1)) (x i) := by
    ext (_ | _ | _ | _ | _ | i) <;> simp +arith [pushMove, mul_assoc, inv, cancel, ht]
  refine (List.foldl_append (l := [1, 2, 3, 4]) (l' := [1, 2, 3, 4])).trans ?_
  rw [once, once]
  ext (_ | _ | _ | _ | _ | i) <;> simp [sq, mul_assoc, inv, cancel, ht]

theorem transforms_upper (a : ℕ → A) : ∃ l r, Transforms [1, 2, 3, 4, 1, 2, 3, 4] a
    fun i => l * (if i = 0 ∨ 4 < i then a i else a 1 * (a 2)⁻¹ * a 3 * (a 4)⁻¹ * a i) * r := by
  refine ⟨a 1 * (a 2)⁻¹ * a 3 * (a 4)⁻¹, ((a 4)⁻¹ * a 3 * (a 2)⁻¹ * a 1) ^ 2, fun i => ?_⟩
  rw [foldl_pushMove (reflection_mul_self_eq_one ..)]
  obtain rfl | h | h : i = 0 ∨ (i ≠ 0 ∧ ¬ 4 < i) ∨ (i ≠ 0 ∧ 4 < i) := by omega
  all_goals simp [-MulAut.conj_apply, conj_reflection, sq, mul_assoc, *]

theorem transforms_lower (a : ℕ → A) : ∃ l r, Transforms [0, 1, 2, 3, 4, 1, 2, 3, 4, 0, 0] a
    fun i => l * (if i = 0 ∨ 4 < i then a i else a i * ((a 4)⁻¹ * a 3 * (a 2)⁻¹ * a 1)) * r := by
  refine ⟨a 0 * ((a 1)⁻¹ * a 2 * (a 3)⁻¹ * a 4) * (a 0)⁻¹,
    (a 0)⁻¹ * (a 4 * (a 3)⁻¹ * a 2 * (a 1)⁻¹) ^ 2 * a 0, fun i => ?_⟩
  rw [List.foldl_cons, show [1, 2, 3, 4, 1, 2, 3, 4, 0, 0] = [1, 2, 3, 4, 1, 2, 3, 4] ++ [0, 0] from rfl,
    List.foldl_append, foldl_pushMove (reflection_mul_self_eq_one ..)]
  obtain rfl | h | h : i = 0 ∨ (i ≠ 0 ∧ 0 < i ∧ ¬ 4 < i) ∨ (i ≠ 0 ∧ 0 < i ∧ 4 < i) := by omega
  all_goals simp [-MulAut.conj_apply, pushMove, conj_reflection, sq, mul_assoc, *]

end MainClauses.AnabelianReciprocity.Tower.Exact.Curve
