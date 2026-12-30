import Mathlib
namespace AbsoluteGrothendieck.DeterminantFactorization.SurfaceGroupHomomorphisms
variable {p : ℕ} {P : Type} [Group P]

structure centralZModHom (p : ℕ) (P : Type) [Group P] where
  z : ZMod p → P
  add : ∀ a b, z (a + b) = z a * z b
  cen : ∀ a x, z a * x = x * z a
theorem centralZModHom_zero (Z : centralZModHom p P) : Z.z 0 = 1 := by
  have := Z.add 0 0
  rw [add_zero] at this
  exact left_eq_mul.1 this
theorem centralZModHom_mul_right_comm (Z : centralZModHom p P) (x y : P) (a : ZMod p) : x * Z.z a * y = x * y * Z.z a := by
  rw [mul_assoc, Z.cen, mul_assoc]
theorem centralZModHom_mul_mul_eq_add (Z : centralZModHom p P) (x : P) (a b : ZMod p) : x * Z.z a * Z.z b = x * Z.z (a + b) := by
  rw [mul_assoc, Z.add]
@[ext] structure heisenbergCentralProduct (Z : centralZModHom p P) where
  x : P
  s : ZMod p
  t : ZMod p
instance gf_mul (Z : centralZModHom p P) : Mul (heisenbergCentralProduct Z) := ⟨fun u v => ⟨u.x * v.x * Z.z (u.s * v.t), u.s + v.s, u.t + v.t⟩⟩
instance gf_one (Z : centralZModHom p P) : One (heisenbergCentralProduct Z) := ⟨⟨1, 0, 0⟩⟩
instance gf_inv (Z : centralZModHom p P) : Inv (heisenbergCentralProduct Z) := ⟨fun u => ⟨u.x⁻¹ * Z.z (u.s * u.t), -u.s, -u.t⟩⟩
variable {Z : centralZModHom p P}
theorem extensionGroup_mul_x (u v : heisenbergCentralProduct Z) : (u * v).x = u.x * v.x * Z.z (u.s * v.t) := rfl
theorem extensionGroup_mul_s (u v : heisenbergCentralProduct Z) : (u * v).s = u.s + v.s := rfl
theorem extensionGroup_mul_t (u v : heisenbergCentralProduct Z) : (u * v).t = u.t + v.t := rfl
theorem extensionGroup_inv_x (u : heisenbergCentralProduct Z) : u⁻¹.x = u.x⁻¹ * Z.z (u.s * u.t) := rfl
theorem heisenbergCentralProduct_inv_s (u : heisenbergCentralProduct Z) : u⁻¹.s = -u.s := rfl
theorem extensionGroup_inv_t (u : heisenbergCentralProduct Z) : u⁻¹.t = -u.t := rfl
theorem extensionGroup_one_x : (1 : heisenbergCentralProduct Z).x = 1 := rfl
theorem extensionGroup_one_s : (1 : heisenbergCentralProduct Z).s = 0 := rfl
theorem extensionGroup_one_t : (1 : heisenbergCentralProduct Z).t = 0 := rfl
instance instGroupHeisenbergCentralProduct (Z : centralZModHom p P) : Group (heisenbergCentralProduct Z) := Group.ofLeftAxioms
  (fun u v w => by
    ext
    · simp only [extensionGroup_mul_x, extensionGroup_mul_s, extensionGroup_mul_t, ← mul_assoc]
      rw [centralZModHom_mul_right_comm Z _ w.x, centralZModHom_mul_mul_eq_add, centralZModHom_mul_mul_eq_add]
      congr 2
      ring
    · simp only [extensionGroup_mul_s, add_assoc]
    · simp only [extensionGroup_mul_t, add_assoc])
  (fun u => by ext <;> simp [extensionGroup_mul_x, extensionGroup_mul_s, extensionGroup_mul_t, extensionGroup_one_x, extensionGroup_one_s, extensionGroup_one_t, centralZModHom_zero])
  (fun u => by
    ext
    · rw [extensionGroup_mul_x, extensionGroup_inv_x, heisenbergCentralProduct_inv_s, centralZModHom_mul_right_comm Z _ u.x, centralZModHom_mul_mul_eq_add, extensionGroup_one_x]
      simp [centralZModHom_zero]
    · simp [extensionGroup_mul_s, heisenbergCentralProduct_inv_s, extensionGroup_one_s]
    · simp [extensionGroup_mul_t, extensionGroup_inv_t, extensionGroup_one_t])
def heisenbergCentralProductEquiv (Z : centralZModHom p P) : heisenbergCentralProduct Z ≃ P × ZMod p × ZMod p :=
  ⟨fun u => (u.x, u.s, u.t), fun q => ⟨q.1, q.2.1, q.2.2⟩, fun _ => rfl, fun _ => rfl⟩
theorem heisenbergCentralProduct_commutator (u v : heisenbergCentralProduct Z) : u * v * u⁻¹ * v⁻¹ =
    ⟨u.x * v.x * u.x⁻¹ * v.x⁻¹ * Z.z (u.s * v.t - v.s * u.t), 0, 0⟩ := by
  ext
  · simp only [extensionGroup_mul_x, extensionGroup_mul_s, extensionGroup_mul_t, extensionGroup_inv_x, heisenbergCentralProduct_inv_s, extensionGroup_inv_t, ← mul_assoc]
    rw [centralZModHom_mul_right_comm Z _ u.x⁻¹]
    simp only [centralZModHom_mul_mul_eq_add]
    rw [centralZModHom_mul_right_comm Z _ v.x⁻¹, centralZModHom_mul_mul_eq_add]
    congr 2
    ring
  · simp [extensionGroup_mul_s, heisenbergCentralProduct_inv_s]
  · simp [extensionGroup_mul_t, extensionGroup_inv_t]
theorem heisenbergCentralProduct_list_prod : ∀ (g : ℕ) (c : Fin g → P) (r : Fin g → ZMod p),
    (List.ofFn fun i => (⟨c i * Z.z (r i), 0, 0⟩ : heisenbergCentralProduct Z)).prod = ⟨(List.ofFn c).prod * Z.z (∑ i, r i), 0, 0⟩
  | 0, _, _ => by ext <;> simp [extensionGroup_one_x, extensionGroup_one_s, extensionGroup_one_t, centralZModHom_zero]
  | g + 1, c, r => by
    rw [List.ofFn_succ, List.prod_cons, heisenbergCentralProduct_list_prod g, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    ext
    · simp only [extensionGroup_mul_x, ← mul_assoc]
      rw [centralZModHom_mul_right_comm Z _ (List.ofFn _).prod, centralZModHom_mul_mul_eq_add, centralZModHom_mul_mul_eq_add]
      simp
    · simp [extensionGroup_mul_s]
    · simp [extensionGroup_mul_t]
end AbsoluteGrothendieck.DeterminantFactorization.SurfaceGroupHomomorphisms
