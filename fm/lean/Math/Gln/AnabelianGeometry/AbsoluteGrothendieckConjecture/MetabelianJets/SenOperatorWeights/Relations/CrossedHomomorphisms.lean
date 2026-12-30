import Mathlib

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
noncomputable section
variable {A M G : Type} [Ring A] [AddCommGroup M] [Module A M] [Group G]

def quotientTrivialSubgroup (ρ : G →* Module.End A M) (N : Submodule A M) : Subgroup G where
  carrier := {y | ∀ n, n - ρ y n ∈ N}
  one_mem' := fun n => by simp
  mul_mem' := fun {y z} hy hz n => by
    have e : n - ρ (y * z) n = (n - ρ z n) + (ρ z n - ρ y (ρ z n)) := by
      rw [map_mul, Module.End.mul_apply]; abel
    rw [e]
    exact add_mem (hz n) (hy _)
  inv_mem' := fun {y} hy n => by
    have e : n - ρ y⁻¹ n = -(ρ y⁻¹ n - ρ y (ρ y⁻¹ n)) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]; abel
    rw [e]
    exact neg_mem (hy _)

theorem mem_of_apply_mem_of_mem_quotientTrivialSubgroup {ρ : G →* Module.End A M} {N : Submodule A M} {P : G} (hP : P ∈ quotientTrivialSubgroup ρ N) {n : M}
    (h : ρ P n ∈ N) : n ∈ N := by
  have := add_mem (hP n) h
  rwa [sub_add_cancel] at this

variable {ρ : G →* Module.End A M} {Φ : G → M} (hΦ : ∀ y z, Φ (y * z) = Φ y + ρ y (Φ z))
include hΦ

theorem crossedHom_map_one₃ : Φ 1 = 0 := by
  have := hΦ 1 1
  rw [mul_one, map_one, Module.End.one_apply] at this
  exact left_eq_add.mp this

theorem crossedHom_act_map_inv (y : G) : ρ y (Φ y⁻¹) = -Φ y := by
  have := hΦ y y⁻¹
  rw [mul_inv_cancel, crossedHom_map_one₃ hΦ] at this
  exact eq_neg_of_add_eq_zero_right this.symm

theorem rl_crossedInvEqZero {y : G} (hy : Φ y = 0) : Φ y⁻¹ = 0 := by
  have := hΦ y⁻¹ y
  rw [inv_mul_cancel, crossedHom_map_one₃ hΦ, hy, map_zero, add_zero] at this
  exact this.symm

theorem crossedHom_commutator_of_right_eq_zero {a b : G} (hb : Φ b = 0) : Φ (a * b * a⁻¹ * b⁻¹) = Φ a - ρ (a * b * a⁻¹) (Φ a) := by
  have e : ρ (a * b) (Φ a⁻¹) = -ρ (a * b * a⁻¹) (Φ a) := by
    rw [← map_neg, ← crossedHom_act_map_inv hΦ a, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
  rw [hΦ, rl_crossedInvEqZero hΦ hb, map_zero, add_zero, hΦ, hΦ, hb, map_zero, add_zero, e, sub_eq_add_neg]

theorem crossedHom_commutator_of_left_eq_zero {a b : G} (ha : Φ a = 0) :
    Φ (a * b * a⁻¹ * b⁻¹) = ρ a (Φ b) - ρ (a * b * a⁻¹ * b⁻¹ * a⁻¹) (ρ a (Φ b)) := by
  have e : ρ (a * b * a⁻¹) (Φ b⁻¹) = -ρ (a * b * a⁻¹ * b⁻¹ * a⁻¹) (ρ a (Φ b)) := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, ← map_neg, ← crossedHom_act_map_inv hΦ b,
      ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
  rw [hΦ, hΦ, rl_crossedInvEqZero hΦ ha, map_zero, add_zero, hΦ, ha, zero_add, e, sub_eq_add_neg]

theorem crossedHom_list_prod_eq_zero (L : List G) (hL : ∀ y ∈ L, Φ y = 0) : Φ L.prod = 0 := by
  induction L with
  | nil => exact crossedHom_map_one₃ hΦ
  | cons y L ih =>
    rw [List.prod_cons, hΦ, hL y List.mem_cons_self, ih fun z hz => hL z (List.mem_cons_of_mem _ hz),
      map_zero, add_zero]

theorem crossedHom_prod_append_cons (L1 L2 : List G) (c : G) (h1 : ∀ y ∈ L1, Φ y = 0) (h2 : ∀ y ∈ L2, Φ y = 0) :
    Φ (L1 ++ c :: L2).prod = ρ L1.prod (Φ c) := by
  rw [List.prod_append, List.prod_cons, hΦ, crossedHom_list_prod_eq_zero hΦ L1 h1, zero_add, hΦ, crossedHom_list_prod_eq_zero hΦ L2 h2, map_zero,
    add_zero]

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
