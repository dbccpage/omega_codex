import Mathlib.RepresentationTheory.Basic

namespace AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation
noncomputable section
variable (p : ℕ)

section
variable {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod p) M]

@[ext] structure semidirectPair (r : Representation (ZMod p) G M) : Type where
  m : M
  y : G

variable {p} (r : Representation (ZMod p) G M)

instance instMulSemidirectPair : Mul (semidirectPair p r) := ⟨fun s t => ⟨s.m + r s.y t.m, s.y * t.y⟩⟩
instance instOneSemidirectPair : One (semidirectPair p r) := ⟨⟨0, 1⟩⟩
instance instInvSemidirectPair : Inv (semidirectPair p r) := ⟨fun s => ⟨-(r s.y⁻¹ s.m), s.y⁻¹⟩⟩

@[simp] theorem semidirect_mul_m (s t : semidirectPair p r) : (s * t).m = s.m + r s.y t.m := rfl
@[simp] theorem semidirect_mul_y (s t : semidirectPair p r) : (s * t).y = s.y * t.y := rfl
@[simp] theorem semidirect_one_m : (1 : semidirectPair p r).m = 0 := rfl
@[simp] theorem semidirect_one_y : (1 : semidirectPair p r).y = 1 := rfl
@[simp] theorem semidirect_inv_m (s : semidirectPair p r) : s⁻¹.m = -(r s.y⁻¹ s.m) := rfl
@[simp] theorem semidirect_inv_y (s : semidirectPair p r) : s⁻¹.y = s.y⁻¹ := rfl

instance instGroupSemidirectPair : Group (semidirectPair p r) where
  mul_assoc s t u := by
    ext
    · simp only [semidirect_mul_m, semidirect_mul_y, map_mul, Module.End.mul_apply, map_add, add_assoc]
    · simp only [semidirect_mul_y, mul_assoc]
  one_mul s := by ext <;> simp
  mul_one s := by ext <;> simp
  inv_mul_cancel s := by ext <;> simp

def semidirectProj : semidirectPair p r →* G where
  toFun s := s.y
  map_one' := rfl
  map_mul' _ _ := rfl

def crossedHomSection (c : G → M) (hc : ∀ y z, c (y * z) = c y + r y (c z)) : G →* semidirectPair p r where
  toFun y := ⟨c y, y⟩
  map_one' := by
    have h := hc 1 1
    simp only [one_mul, map_one, Module.End.one_apply, left_eq_add] at h
    ext
    · exact h
    · rfl
  map_mul' y z := by
    ext
    · exact hc y z
    · rfl

theorem semidirect_commutator_eq (u v : semidirectPair p r) : u * v * u⁻¹ * v⁻¹ =
    ⟨u.m - r (u.y * v.y * u.y⁻¹) u.m + r u.y v.m - r (u.y * v.y * u.y⁻¹ * v.y⁻¹) v.m,
      u.y * v.y * u.y⁻¹ * v.y⁻¹⟩ := by
  ext
  · simp only [semidirect_mul_m, semidirect_inv_m, semidirect_mul_y, semidirect_inv_y, map_mul, Module.End.mul_apply, map_neg]
    abel
  · rfl

def prefixProd : {g : ℕ} → (Fin g → G) → Fin g → G
  | 0, _ => Fin.elim0
  | _ + 1, c => Fin.cases 1 (fun j => c 0 * prefixProd (fun i => c i.succ) j)

theorem semidirect_prod_ofFn_eq (g : ℕ) : ∀ s : Fin g → semidirectPair p r, (List.ofFn s).prod =
    ⟨∑ j, r (prefixProd (fun i => (s i).y) j) (s j).m, (List.ofFn fun i => (s i).y).prod⟩ := by
  induction g with
  | zero => intro s; ext <;> simp
  | succ g ih =>
    intro s
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => s i.succ), List.ofFn_succ (f := fun i => (s i).y),
      List.prod_cons]
    ext
    · simp [Fin.sum_univ_succ, prefixProd, map_mul, Module.End.mul_apply, map_sum]
    · simp
end

section
variable {G : Type} [Group G] {g : ℕ} (A B : Fin g → G)

def generatorCommutator₃ (j : Fin g) : G := A j * B j * (A j)⁻¹ * (B j)⁻¹

def relatorFoxDerivFst (j : Fin g) : MonoidAlgebra (ZMod p) G :=
  MonoidAlgebra.single (prefixProd (generatorCommutator₃ A B) j) 1 -
    MonoidAlgebra.single (prefixProd (generatorCommutator₃ A B) j * (A j * B j * (A j)⁻¹)) 1
def relatorFoxDerivSnd (j : Fin g) : MonoidAlgebra (ZMod p) G :=
  MonoidAlgebra.single (prefixProd (generatorCommutator₃ A B) j * A j) 1 -
    MonoidAlgebra.single (prefixProd (generatorCommutator₃ A B) j * generatorCommutator₃ A B j) 1

variable {M : Type} [AddCommGroup M] [Module (ZMod p) M] (r : Representation (ZMod p) G M)

theorem semidirectPair_prod_commutators (mA mB : Fin g → M) :
    (List.ofFn fun j => (⟨mA j, A j⟩ : semidirectPair p r) * ⟨mB j, B j⟩ * (⟨mA j, A j⟩ : semidirectPair p r)⁻¹ *
      (⟨mB j, B j⟩ : semidirectPair p r)⁻¹).prod =
    ⟨∑ j, (r.asAlgebraHom (relatorFoxDerivFst p A B j) (mA j) + r.asAlgebraHom (relatorFoxDerivSnd p A B j) (mB j)),
      (List.ofFn (generatorCommutator₃ A B)).prod⟩ := by
  rw [semidirect_prod_ofFn_eq]
  simp only [semidirect_commutator_eq]
  ext
  · dsimp only
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [relatorFoxDerivFst, relatorFoxDerivSnd, map_sub, Representation.asAlgebraHom_single_one, LinearMap.sub_apply,
      map_mul, Module.End.mul_apply, map_add]
    have e : (fun i => A i * B i * (A i)⁻¹ * (B i)⁻¹) = generatorCommutator₃ A B := rfl
    rw [e]
    simp only [generatorCommutator₃, map_mul, Module.End.mul_apply]
    abel
  · rfl
end

end
end AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation
