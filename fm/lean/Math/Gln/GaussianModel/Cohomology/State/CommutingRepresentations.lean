import Mathlib.RingTheory.PiTensorProduct
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.Algebra.Algebra.Subalgebra.Basic

noncomputable section

namespace GaussianCohomology.State
open PiTensorProduct
open scoped TensorProduct
variable {k A A' B : Type} [Field k] [Ring A] [Ring A'] [Algebra k A] [Ring B] [Algebra k B] {m : ℕ} {f g : Fin m → A}

def orderedProd (f : Fin m → A) : A := (List.ofFn f).prod

@[simp] theorem orderedProd_zero (f : Fin 0 → A) : orderedProd f = 1 := rfl
theorem orderedProd_succ (f : Fin (m + 1) → A) : orderedProd f = f 0 * orderedProd fun i : Fin m => f i.succ := by simp [orderedProd, List.ofFn_succ]

theorem orderedProd_mul (c : Pairwise fun i j => Commute (f i) (g j)) : (orderedProd fun i => f i * g i) = orderedProd f * orderedProd g := by
  induction m with
  | zero => simp
  | succ m h =>
    simp only [orderedProd_succ]
    rw [h fun i j n => c (by simpa), Commute.mul_mul_mul_comm]
    exact Commute.list_prod_right _ _ (List.forall_mem_ofFn_iff.2 fun i => (c i.succ_ne_zero).symm)

theorem orderedProd_single (i : Fin m) (x : A) : orderedProd (Pi.mulSingle i x) = x := by
  rw [orderedProd, List.ofFn_eq_map, List.prod_map_eq_pow_single i _ (by simp +contextual)]; simp

theorem lprod_mem {S : Type} [SetLike S A] [SubmonoidClass S A] {H : S} (h : ∀ i, f i ∈ H) : orderedProd f ∈ H := list_prod_mem (List.forall_mem_ofFn_iff.2 h)

theorem commute_orderedProd {x : A} (h : ∀ i, Commute x (f i)) : Commute x (orderedProd f) := .list_prod_right _ _ (List.forall_mem_ofFn_iff.2 h)

theorem map_lprod {F : Type} [FunLike F A A'] [MonoidHomClass F A A'] (φ : F) (f : Fin m → A) : φ (orderedProd f) = orderedProd fun i => φ (f i) := by
  simp [orderedProd, map_list_prod, Function.comp_def]

theorem orderedProd_eq_mul (i : Fin m) {x : A} (e : g i = x * f i) (h : ∀ j ≠ i, g j = f j ∧ Commute x (f j)) : orderedProd g = x * orderedProd f := by
  rw [← orderedProd_single i x, ← orderedProd_mul fun a b n => by obtain rfl | e := eq_or_ne a i; exacts [by simpa using (h b n.symm).2, by simp [e]]]
  exact congrArg _ (funext fun j => by by_cases e : j = i <;> simp_all)

theorem orderedProd_singleAlgHom (b : Fin m → B) : (orderedProd fun i => singleAlgHom (R := k) (A := fun _ => B) i (b i)) = tprod k b := by
  have : (List.ofFn fun i => Pi.mulSingle (M := fun _ => B) i (b i)).prod = b := funext fun j => by
    simpa [Pi.list_prod_apply, Function.comp_def, orderedProd, Pi.mulSingle_apply, eq_comm] using
      (congrArg orderedProd (funext fun i => by grind : (fun i => if j = i then b i else 1) = Pi.mulSingle j (b j))).trans (orderedProd_single ..)
  simpa [map_list_prod, orderedProd, Function.comp_def, -tprodMonoidHom_apply] using! congr(tprodMonoidHom k $this)

def joint (α : Fin m → B →ₗ[k] A) : (⨂[k] _ : Fin m, B) →ₗ[k] A := lift ((MultilinearMap.mkPiAlgebraFin k m A).compLinearMap α)

variable {α : Fin m → B →ₗ[k] A}

@[simp] theorem joint_tprod (b : Fin m → B) : joint α (tprod k b) = orderedProd fun i => α i (b i) := by simp [joint, orderedProd]

theorem joint_one : joint α 1 = orderedProd fun i => α i 1 := joint_tprod 1

theorem joint_mem {H : Subalgebra k A} (h : ∀ i b, α i b ∈ H) (c) : joint α c ∈ H :=
  c.induction_on (fun _ _ => by rw [map_smul, joint_tprod]; exact H.smul_mem (lprod_mem fun _ => h ..) _) (by simp +contextual [add_mem])

variable (mul : ∀ i a b, α i (a * b) = α i a * α i b) (c : Pairwise fun i j => ∀ a b, Commute (α i a) (α j b))
include mul c

theorem joint_mul : ∀ a b, joint α (a * b) = joint α a * joint α b := (LinearMap.map_mul_iff _).2 <| by
  ext a b; simp [mul, orderedProd_mul fun i j n => c n (a i) (b j)]

theorem joint_single (i : Fin m) (b : B) : joint α (singleAlgHom (R := k) (A := fun _ => B) i b) = α i b * joint α 1 := by
  rw [singleAlgHom_apply, joint_tprod, joint_one]
  exact orderedProd_eq_mul i (by simp [← mul]) fun j n => ⟨by simp [n], c n.symm ..⟩

theorem commute_joint (i : Fin m) (b : B) : Commute (α i b) (joint α 1) := joint_one (α := α) ▸ commute_orderedProd fun j => by
  obtain rfl | n := eq_or_ne i j
  · simp [Commute, SemiconjBy, ← mul]
  · exact c n ..

end GaussianCohomology.State
