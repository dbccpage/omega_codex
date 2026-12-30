import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.EigenspaceIntertwiners.Generators
noncomputable section
open Polynomial IntermediateField Matrix

namespace PadicSections.G.EigenspaceIntertwinerData
open PadicSections.G.MinpolyKernelDimension

variable {F L : Type} [Field F] [Field L] [Algebra F L] (D : D1 F L)

theorem D1.freeAlgebraEval_eq_conj (p : D.Fr) : D.evW p = D.EigenspaceEquivSubspace.conj (D.evK p) := by
  ext w
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  obtain ⟨u, rfl⟩ := D.EigenspaceEquivSubspace.surjective w
  rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, D.Le_apply, D.Le_apply,
    D.Lm_ev]

theorem D1.finrank_range_eigenspaceEval : Module.finrank F (Subalgebra.toSubmodule D.evK.range) = 4 * D.d := by
  have e : Subalgebra.toSubmodule D.evW.range = (Subalgebra.toSubmodule D.evK.range).map
      (D.EigenspaceEquivSubspace.conj : Module.End F D.EigenspaceOverK →ₗ[F] Module.End F D.W) := by
    ext x
    simp only [Subalgebra.mem_toSubmodule, AlgHom.mem_range, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨D.evK p, ⟨p, rfl⟩, (D.freeAlgebraEval_eq_conj p).symm⟩
    · rintro ⟨y, ⟨p, rfl⟩, rfl⟩
      exact ⟨p, D.freeAlgebraEval_eq_conj p⟩
  have h := LinearEquiv.finrank_map_eq D.EigenspaceEquivSubspace.conj (Subalgebra.toSubmodule D.evK.range)
  rw [← e, D.range_freeAlgebraEval_eq_adjoin] at h
  rw [← h]
  exact D.hA

instance D1.smulCommClass_eigenspace : SMulCommClass D.K F D.EigenspaceOverK := IsScalarTower.to_smulCommClass'
instance D1.modE : Module F (D.EigenspaceOverK →ₗ[D.K] D.EigenspaceOverK) := LinearMap.module
instance D1.moduleEndEigenspace : Module D.K (D.EigenspaceOverK →ₗ[D.K] D.EigenspaceOverK) := LinearMap.module

abbrev D1.KLinearEndomorphisms : Submodule F (Module.End F D.EigenspaceOverK) :=
  LinearMap.range (LinearMap.restrictScalarsₗ F D.K D.EigenspaceOverK D.EigenspaceOverK F)

theorem D1.eigenspaceEval_mem_kLinearEndomorphisms (p : D.Fr) : D.evK p ∈ D.KLinearEndomorphisms := by
  induction p using FreeAlgebra.induction with
  | grade0 c =>
    refine LinearMap.mem_range.mpr ⟨algebraMap F D.K c • LinearMap.id, ?_⟩
    ext u
    simp [algebraMap_smul]
  | grade1 x =>
    cases x with
    | none => exact LinearMap.mem_range.mpr ⟨D.EigenvalueScalarMap, by simp [D1.evK, D1.eigenspaceGeneratorOverK]⟩
    | some i => exact LinearMap.mem_range.mpr ⟨D.EigenspaceAction i, by simp [D1.evK, D1.eigenspaceGeneratorOverK]⟩
  | mul a b ha hb =>
    obtain ⟨T1, h1⟩ := LinearMap.mem_range.mp ha
    obtain ⟨T2, h2⟩ := LinearMap.mem_range.mp hb
    refine LinearMap.mem_range.mpr ⟨T1 * T2, ?_⟩
    rw [map_mul D.evK a b, ← h1, ← h2]
    rfl
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

theorem D1.finrank_kLinearEndomorphisms : Module.finrank F D.KLinearEndomorphisms = 4 * D.d := by
  have hi : Function.Injective (LinearMap.restrictScalarsₗ F D.K D.EigenspaceOverK D.EigenspaceOverK F) :=
    LinearMap.restrictScalars_injective F
  rw [D1.KLinearEndomorphisms, LinearMap.finrank_range_of_inj hi, ← Module.finrank_mul_finrank F D.K,
    Module.finrank_linearMap, D.finrank_eigenspaceOverK, adjoin.finrank D.hθ]
  ring

theorem D1.range_eigenspaceEval_eq_kLinearEndomorphisms : Subalgebra.toSubmodule D.evK.range = D.KLinearEndomorphisms := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨p, rfl⟩
    exact D.eigenspaceEval_mem_kLinearEndomorphisms p
  · rw [D.finrank_range_eigenspaceEval, D.finrank_kLinearEndomorphisms]

theorem D1.exists_eigenspaceEval_eq_restrictScalars (T : D.EigenspaceOverK →ₗ[D.K] D.EigenspaceOverK) : ∃ p, D.evK p = T.restrictScalars F := by
  have : T.restrictScalars F ∈ Subalgebra.toSubmodule D.evK.range := by
    rw [D.range_eigenspaceEval_eq_kLinearEndomorphisms]
    exact LinearMap.mem_range.mpr ⟨T, rfl⟩
  obtain ⟨p, hp⟩ := this
  exact ⟨p, hp⟩

end PadicSections.G.EigenspaceIntertwinerData
