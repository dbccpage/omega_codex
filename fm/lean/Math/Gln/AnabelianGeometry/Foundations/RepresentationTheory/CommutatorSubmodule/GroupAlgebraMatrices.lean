import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitWords.Statements

noncomputable section

open Matrix

namespace PadicSections
namespace G
namespace Hzk

section
variable {W G E : Type} [CommRing W] [Group G] [Fintype G] [AddCommGroup E] [Module W E]
  (ρ : Representation W G E)

theorem asAlgebraHom_apply_mem_of_invariant (N : Submodule W E) (hN : ∀ g, ∀ x ∈ N, ρ g x ∈ N)
    (a : MonoidAlgebra W G) : ∀ x ∈ N, ρ.asAlgebraHom a x ∈ N := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => intro x _; simp
  | add a b ha hb => intro x hx; rw [map_add, LinearMap.add_apply]; exact add_mem (ha x hx) (hb x hx)
  | single g b =>
    intro x hx
    rw [Representation.asAlgebraHom_single, LinearMap.smul_apply]
    exact N.smul_mem _ (hN g x hx)

theorem asAlgebraHom_apply_comm_of_equivariant (L : Module.End W E) (hL : ∀ g x, ρ g (L x) = L (ρ g x))
    (a : MonoidAlgebra W G) (x : E) : ρ.asAlgebraHom a (L x) = L (ρ.asAlgebraHom a x) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb, map_add]
  | single g b =>
    rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, LinearMap.smul_apply, hL,
      map_smul]

variable {n : ℕ}

theorem monoidAlgebraMatrixAction_add (A : Matrix (Fin n) (Fin n) (MonoidAlgebra W G)) (m m' : Fin n → E) :
    monoidAlgebraMatrixAction ρ A (m + m') = monoidAlgebraMatrixAction ρ A m + monoidAlgebraMatrixAction ρ A m' := by
  funext c; simp [monoidAlgebraMatrixAction, Finset.sum_add_distrib]

theorem groupAlgebraAct_smul_vec (A : Matrix (Fin n) (Fin n) (MonoidAlgebra W G)) (a : W) (m : Fin n → E) :
    monoidAlgebraMatrixAction ρ A (a • m) = a • monoidAlgebraMatrixAction ρ A m := by
  funext c; simp [monoidAlgebraMatrixAction, Finset.smul_sum]

theorem groupAlgebraAct_smul_matrix (A : Matrix (Fin n) (Fin n) (MonoidAlgebra W G)) (a : W) (m : Fin n → E) :
    monoidAlgebraMatrixAction ρ (a • A) m = a • monoidAlgebraMatrixAction ρ A m := by
  funext c; simp [monoidAlgebraMatrixAction, Finset.smul_sum, Matrix.smul_apply]

theorem monoidAlgebraMatrixAction_mul (A B : Matrix (Fin n) (Fin n) (MonoidAlgebra W G)) (m : Fin n → E) :
    monoidAlgebraMatrixAction ρ (A * B) m = monoidAlgebraMatrixAction ρ A (monoidAlgebraMatrixAction ρ B m) := by
  funext c
  simp only [monoidAlgebraMatrixAction, Matrix.mul_apply, map_sum, map_mul, LinearMap.sum_apply, Module.End.mul_apply]
  rw [Finset.sum_comm]

theorem monoidAlgebraMatrixAction_mem (N : Submodule W E) (hN : ∀ g, ∀ x ∈ N, ρ g x ∈ N)
    (A : Matrix (Fin n) (Fin n) (MonoidAlgebra W G)) (m : Fin n → E) (hm : ∀ d, m d ∈ N) :
    ∀ c, monoidAlgebraMatrixAction ρ A m c ∈ N := by
  intro c
  exact Submodule.sum_mem _ fun d _ => asAlgebraHom_apply_mem_of_invariant ρ N hN _ _ (hm d)

theorem monoidAlgebraMatrixAction_comm (L : Module.End W E) (hL : ∀ g x, ρ g (L x) = L (ρ g x))
    (A : Matrix (Fin n) (Fin n) (MonoidAlgebra W G)) (m : Fin n → E) :
    monoidAlgebraMatrixAction ρ A (fun c => L (m c)) = fun c => L (monoidAlgebraMatrixAction ρ A m c) := by
  funext c
  simp only [monoidAlgebraMatrixAction, map_sum]
  exact Finset.sum_congr rfl fun d _ => asAlgebraHom_apply_comm_of_equivariant ρ L hL _ _

end

end Hzk
end G
end PadicSections
