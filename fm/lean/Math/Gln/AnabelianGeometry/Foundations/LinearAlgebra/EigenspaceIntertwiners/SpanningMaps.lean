import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.EigenspaceIntertwiners.EndomorphismAction
noncomputable section
open Polynomial IntermediateField Matrix

namespace PadicSections.G.EigenspaceIntertwinerData
open PadicSections.G.MinpolyKernelDimension

variable {F L : Type} [Field F] [Field L] [Algebra F L] (D : D2 F L)

theorem D2.generator_equiv_eq_equiv_eigenvalueScalar (u : D.EigenspaceOverK) : D.g none (D.EigenspaceEquivSubspace u) = D.EigenspaceEquivSubspace (D.EigenvalueScalarMap u) := by
  rw [D.Le_apply, D.Le_apply, D.map_eigenvalueScalarMap_eq_generator]
theorem D2.Le_MK (i : D.ι) (u : D.EigenspaceOverK) : D.g (some i) (D.EigenspaceEquivSubspace u) = D.EigenspaceEquivSubspace (D.EigenspaceAction i u) := by
  rw [D.Le_apply, D.Le_apply, D.Lm_MK]
theorem D2.target_generator_equiv_eq_smul (y : D.EK') : D.g' none (D.Le' y) = D.N • D.Le' (D.TK' y) := by
  rw [D.Le'_apply, D.Le'_apply, D.target_generator_map_eq_smul, Nat.cast_smul_eq_nsmul]
theorem D2.Le'_MK' (i : D.ι) (y : D.EK') : D.g' (some i) (D.Le' y) = D.Le' (D.MK' i y) := by
  rw [D.Le'_apply, D.Le'_apply, D.Lm'_MK']

def D2.ps (x : D.EK') : D.W →ₗ[F] D.W' :=
  (D.Le' : D.EK' →ₗ[F] D.W') ∘ₗ D.ph x ∘ₗ (D.EigenspaceEquivSubspace.symm : D.W →ₗ[F] D.EigenspaceOverK)

theorem D2.ps_Le (x : D.EK') (u : D.EigenspaceOverK) : D.ps x (D.EigenspaceEquivSubspace u) = D.Le' (D.ph x u) := by
  simp [D2.ps]

theorem D2.ps_n (x : D.EK') : D.N • (D.ps x ∘ₗ D.g none) = D.g' none ∘ₗ D.ps x := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨u, rfl⟩ := D.EigenspaceEquivSubspace.surjective w
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, D.generator_equiv_eq_equiv_eigenvalueScalar, D.ps_Le, D.ps_Le,
    D.ph_TK_apply, D.target_generator_equiv_eq_smul]

theorem D2.ps_s (x : D.EK') (i : D.ι) : D.ps x ∘ₗ D.g (some i) = D.g' (some i) ∘ₗ D.ps x := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨u, rfl⟩ := D.EigenspaceEquivSubspace.surjective w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, D.Le_MK, D.ps_Le, D.ps_Le, D.ph_MK_apply, D.Le'_MK']

theorem D2.clause2 : ∃ (n : ℕ) (ψ : Fin n → D.W →ₗ[F] D.W'), ⨆ i, LinearMap.range (ψ i) = ⊤ ∧
    ∀ i, D.N • (ψ i ∘ₗ D.g none) = D.g' none ∘ₗ ψ i ∧ ∀ j, ψ i ∘ₗ D.g (some j) = D.g' (some j) ∘ₗ ψ i := by
  set r := Module.finrank F D.EK'
  set b' := Module.finBasis F D.EK'
  let ψ0 : Fin 2 × Fin r → D.W →ₗ[F] D.W' := fun q => D.ps (D.InducedEigenspaceAction (D.sk q.1) (b' q.2))
  refine ⟨2 * r, fun i => ψ0 (finProdFinEquiv.symm i), ?_, fun i => ⟨D.ps_n _, fun j => D.ps_s _ j⟩⟩
  rw [Equiv.iSup_comp (g := fun q => LinearMap.range (ψ0 q)) finProdFinEquiv.symm]
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := D.Le'.surjective y
  have hb : ∀ j, D.Le' (b' j) ∈ ⨆ q, LinearMap.range (ψ0 q) := by
    intro j
    rw [D.eq_add_inducedEigenspaceAction_basis (b' j), map_add, ← D.ps_Le, ← D.ps_Le]
    exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem (0, j) ⟨_, rfl⟩)
      (Submodule.mem_iSup_of_mem (1, j) ⟨_, rfl⟩)
  rw [← b'.sum_repr x, map_sum]
  exact Submodule.sum_mem _ fun j _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (hb j)

end PadicSections.G.EigenspaceIntertwinerData
