import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.TensorAction

noncomputable section
namespace PadicSections
namespace G
namespace RegularFormTensorAction
open TensorProduct Module

variable {k S F M : Type} [Field k] [CommRing S] [Algebra k S] [Field F] [Algebra k F]
  [AddCommGroup M] [Module k M] [Module F M] [IsScalarTower k F M]

theorem Tsub_repr {R : Submodule k M} {z : S ⊗[k] M} (hz : z ∈ Tsub R) :
    ∃ (ι : Type) (ss : Finset ι) (e : ι → S) (r : ι → M), (∀ i, r i ∈ R) ∧
      z = ∑ i ∈ ss, e i ⊗ₜ[k] r i := by
  classical
  let b := Basis.ofVectorSpace k S
  obtain ⟨ss, h⟩ := decomp b z
  exact ⟨_, ss, fun i => b i, fun i => ev (b.coord i) z, fun i => mem_Tsub.1 hz _, h ss le_rfl⟩

theorem ev_act_tmul (l : S →ₗ[k] k) (s : S) (f : F) (z : S ⊗[k] M) :
    ev l (act (s ⊗ₜ[k] f) z) = f • ev (l ∘ₗ LinearMap.mulLeft k s) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
  | tmul s' m =>
    rw [act_tmul_tmul, ev_tmul, ev_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    exact smul_comm _ _ _

theorem act_mem (O : Submodule k F) (R : Submodule k M) (hOR : ∀ f ∈ O, ∀ r ∈ R, f • r ∈ R)
    {a : S ⊗[k] F} (ha : a ∈ Tsub O) {z : S ⊗[k] M} (hz : z ∈ Tsub R) : act a z ∈ Tsub R := by
  obtain ⟨ι, ss, e, f, hf, rfl⟩ := Tsub_repr ha
  rw [map_sum, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ => mem_Tsub.2 fun l => by
    rw [ev_act_tmul]; exact hOR _ (hf i) _ (mem_Tsub.1 hz _)

theorem mul_mem' (O : Submodule k F) (hOO : ∀ f ∈ O, ∀ g ∈ O, f * g ∈ O) {a b : S ⊗[k] F}
    (ha : a ∈ Tsub O) (hb : b ∈ Tsub O) : a * b ∈ Tsub O := by
  rw [← act_self]
  exact act_mem O O (fun f hf g hg => by rw [smul_eq_mul]; exact hOO f hf g hg) ha hb

theorem one_mem' (O : Submodule k F) (h1 : (1 : F) ∈ O) : (1 : S ⊗[k] F) ∈ Tsub O := by
  rw [Algebra.TensorProduct.one_def]; exact tmul_mem_Tsub _ h1

theorem pow_mem' (O : Submodule k F) (hOO : ∀ f ∈ O, ∀ g ∈ O, f * g ∈ O) (h1 : (1 : F) ∈ O)
    {a : S ⊗[k] F} (ha : a ∈ Tsub O) (n : ℕ) : a ^ n ∈ Tsub O := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem' O h1
  | succ n ih => rw [pow_succ]; exact mul_mem' O hOO ih ha

theorem tensorEval_tensorDerivation (D : Derivation k F M) (l : S →ₗ[k] k) (a : S ⊗[k] F) :
    ev l (dl D a) = D (ev l a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul s f => rw [dl_apply_tmul_derivation, ev_tmul, ev_tmul, D.map_smul]

theorem tensorDerivation_mem (D : Derivation k F M) (O : Submodule k F) (R : Submodule k M)
    (hD : ∀ f ∈ O, D f ∈ R) {a : S ⊗[k] F} (ha : a ∈ Tsub O) : dl D a ∈ Tsub R :=
  mem_Tsub.2 fun l => by rw [tensorEval_tensorDerivation]; exact hD _ (mem_Tsub.1 ha l)

theorem ev_alg (e : S →ₐ[k] k) (s : S) (f : F) (z : S ⊗[k] M) :
    ev e.toLinearMap (act (s ⊗ₜ[k] f) z) = e s • f • ev e.toLinearMap z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add, smul_add]
  | tmul s' m =>
    rw [act_tmul_tmul, ev_tmul, ev_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      map_mul, mul_smul, smul_comm (e s') f m]

end RegularFormTensorAction
end G
end PadicSections
