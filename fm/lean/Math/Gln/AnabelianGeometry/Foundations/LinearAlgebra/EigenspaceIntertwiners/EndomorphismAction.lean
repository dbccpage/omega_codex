import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.EigenspaceIntertwiners.TargetAction
noncomputable section
open Polynomial IntermediateField Matrix

namespace PadicSections.G.EigenspaceIntertwinerData
open PadicSections.G.MinpolyKernelDimension

variable {F L : Type} [Field F] [Field L] [Algebra F L] (D : D2 F L)

def D2.InducedEigenspaceAction (T : D.EigenspaceOverK →ₗ[D.K] D.EigenspaceOverK) : Module.End F D.EK' := D.targetEigenspaceEval (Classical.choose (D.exists_eigenspaceEval_eq_restrictScalars T))

theorem D2.Gm_eq (T : D.EigenspaceOverK →ₗ[D.K] D.EigenspaceOverK) (p : D.Fr) (hp : D.evK p = T.restrictScalars F) :
    D.InducedEigenspaceAction T = D.targetEigenspaceEval p := by
  have h0 := Classical.choose_spec (D.exists_eigenspaceEval_eq_restrictScalars T)
  have h1 : D.evK (Classical.choose (D.exists_eigenspaceEval_eq_restrictScalars T) - p) = 0 := by
    rw [map_sub, h0, hp, sub_self]
  have h2 := D.ker_le _ h1
  rw [map_sub, sub_eq_zero] at h2
  exact h2

theorem D2.Gm_mul (T1 T2 : D.EigenspaceOverK →ₗ[D.K] D.EigenspaceOverK) : D.InducedEigenspaceAction (T1 * T2) = D.InducedEigenspaceAction T1 * D.InducedEigenspaceAction T2 := by
  obtain ⟨p1, h1⟩ := D.exists_eigenspaceEval_eq_restrictScalars T1
  obtain ⟨p2, h2⟩ := D.exists_eigenspaceEval_eq_restrictScalars T2
  rw [D.Gm_eq T1 p1 h1, D.Gm_eq T2 p2 h2, D.Gm_eq (T1 * T2) (p1 * p2) (by rw [map_mul, h1, h2]; rfl),
    map_mul]

theorem D2.Gm_add (T1 T2 : D.EigenspaceOverK →ₗ[D.K] D.EigenspaceOverK) : D.InducedEigenspaceAction (T1 + T2) = D.InducedEigenspaceAction T1 + D.InducedEigenspaceAction T2 := by
  obtain ⟨p1, h1⟩ := D.exists_eigenspaceEval_eq_restrictScalars T1
  obtain ⟨p2, h2⟩ := D.exists_eigenspaceEval_eq_restrictScalars T2
  rw [D.Gm_eq T1 p1 h1, D.Gm_eq T2 p2 h2, D.Gm_eq (T1 + T2) (p1 + p2) (by rw [map_add, h1, h2]; rfl),
    map_add]

theorem D2.Gm_one : D.InducedEigenspaceAction 1 = 1 := by
  rw [D.Gm_eq 1 1 (by rw [map_one]; rfl), map_one]

theorem D2.Gm_MK (i : D.ι) : D.InducedEigenspaceAction (D.EigenspaceAction i) = (D.MK' i).restrictScalars F := by
  rw [D.Gm_eq (D.EigenspaceAction i) (FreeAlgebra.ι F (some i)) (by simp [D1.evK, D1.eigenspaceGeneratorOverK])]
  simp [D2.targetEigenspaceEval, D2.targetEigenspaceGenerator]

theorem D2.inducedEigenspaceAction_eigenvalueScalar : D.InducedEigenspaceAction D.EigenvalueScalarMap = D.TK'.restrictScalars F := by
  rw [D.Gm_eq D.EigenvalueScalarMap (FreeAlgebra.ι F none) (by simp [D1.evK, D1.eigenspaceGeneratorOverK])]
  simp [D2.targetEigenspaceEval, D2.targetEigenspaceGenerator]

def D2.eu (u : D.EigenspaceOverK) : D.EigenspaceOverK →ₗ[D.K] D.EigenspaceOverK := (D.bK.coord 0).smulRight u

theorem D2.eigenvectorEndomorphism_add (u v : D.EigenspaceOverK) : D.eu (u + v) = D.eu u + D.eu v := by
  refine LinearMap.ext fun x => ?_
  simp [D2.eu, smul_add]

theorem D2.eigenvectorEndomorphism_smul (c : F) (u : D.EigenspaceOverK) : D.eu (c • u) = c • D.eu u := by
  refine LinearMap.ext fun x => ?_
  simp only [D2.eu, LinearMap.smulRight_apply, LinearMap.smul_apply]
  rw [smul_comm]

theorem D2.eu_MK_apply (i : D.ι) (u : D.EigenspaceOverK) : D.eu (D.EigenspaceAction i u) = D.EigenspaceAction i * D.eu u := by
  refine LinearMap.ext fun x => ?_
  simp [D2.eu]

theorem D2.eu_TK_apply (u : D.EigenspaceOverK) : D.eu (D.EigenvalueScalarMap u) = D.EigenvalueScalarMap * D.eu u := by
  refine LinearMap.ext fun x => ?_
  simp [D2.eu]

def D2.ph (x : D.EK') : D.EigenspaceOverK →ₗ[F] D.EK' where
  toFun u := D.InducedEigenspaceAction (D.eu u) x
  map_add' u v := by rw [D.eigenvectorEndomorphism_add, D.Gm_add, LinearMap.add_apply]
  map_smul' c u := by
    obtain ⟨p, hp⟩ := D.exists_eigenspaceEval_eq_restrictScalars (D.eu u)
    rw [D.eigenvectorEndomorphism_smul, D.Gm_eq (c • D.eu u) (c • p) (by rw [map_smul, hp]; rfl), D.Gm_eq _ p hp, map_smul,
      LinearMap.smul_apply, RingHom.id_apply]

theorem D2.ph_MK_apply (x : D.EK') (i : D.ι) (u : D.EigenspaceOverK) : D.ph x (D.EigenspaceAction i u) = D.MK' i (D.ph x u) := by
  show D.InducedEigenspaceAction (D.eu (D.EigenspaceAction i u)) x = _
  rw [D.eu_MK_apply, D.Gm_mul, D.Gm_MK]
  rfl

theorem D2.ph_TK_apply (x : D.EK') (u : D.EigenspaceOverK) : D.ph x (D.EigenvalueScalarMap u) = D.TK' (D.ph x u) := by
  show D.InducedEigenspaceAction (D.eu (D.EigenvalueScalarMap u)) x = _
  rw [D.eu_TK_apply, D.Gm_mul, D.inducedEigenspaceAction_eigenvalueScalar]
  rfl

def D2.sk (k : Fin 2) : D.EigenspaceOverK →ₗ[D.K] D.EigenspaceOverK := (D.bK.coord k).smulRight (D.bK 0)

theorem D2.sum_one : D.eu (D.bK 0) * D.sk 0 + D.eu (D.bK 1) * D.sk 1 = 1 := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.add_apply, Module.End.mul_apply, D2.eu, D2.sk, LinearMap.smulRight_apply,
    LinearMap.map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Module.End.one_apply]
  have := D.bK.sum_repr v
  rw [Fin.sum_univ_two] at this
  simpa using this

theorem D2.eq_add_inducedEigenspaceAction_basis (x : D.EK') : x = D.ph (D.InducedEigenspaceAction (D.sk 0) x) (D.bK 0) + D.ph (D.InducedEigenspaceAction (D.sk 1) x) (D.bK 1) := by
  show x = D.InducedEigenspaceAction (D.eu (D.bK 0)) (D.InducedEigenspaceAction (D.sk 0) x) + D.InducedEigenspaceAction (D.eu (D.bK 1)) (D.InducedEigenspaceAction (D.sk 1) x)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← D.Gm_mul, ← D.Gm_mul, ← LinearMap.add_apply,
    ← D.Gm_add, D.sum_one, D.Gm_one, Module.End.one_apply]

end PadicSections.G.EigenspaceIntertwinerData
