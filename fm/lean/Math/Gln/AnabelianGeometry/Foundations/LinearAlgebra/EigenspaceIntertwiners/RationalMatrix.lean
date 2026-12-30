import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.EigenspaceIntertwiners.SpanningMaps
noncomputable section
open Polynomial IntermediateField Matrix

namespace PadicSections.G.EigenspaceIntertwinerData
open PadicSections.G.MinpolyKernelDimension

variable {F L : Type} [Field F] [Field L] [Algebra F L]

theorem D1.kill (D : D1 F L) {m : ℕ} (Q : Matrix (Fin m) (Fin D.w) F) (hQ : ∀ v : D.W, Q *ᵥ v.1 = 0)
    (u : D.EigenspaceOverK) : Q.map (algebraMap F D.K) *ᵥ u.1 = 0 := by
  apply eq_zero_of_functional_mul_pow_eq_zero D.hθ
  intro k
  rw [← Matrix.mulVec_smul, lv_map_mulVec]
  exact hQ (D.EigenspaceToSubspace ⟨D.t ^ k • u.1, D.EigenspaceOverK.smul_mem _ u.2⟩)

variable (D : D2 F L)

def D2.targetGeneratorMatrixOverL : Option D.ι → Matrix (Fin D.w') (Fin D.w') L
  | none => algebraMap L _ D.θ
  | some i => D.ML' i
def D2.targetFreeAlgebraEvalOverL : D.Fr →ₐ[F] Matrix (Fin D.w') (Fin D.w') L := FreeAlgebra.lift F D.targetGeneratorMatrixOverL

theorem D2.evL'_B (p : D.Fr) (n : Fin D.nB) : D.targetFreeAlgebraEvalOverL p * D.B n = D.B n * D.evR p := by
  induction p using FreeAlgebra.induction with
  | grade0 c => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 x =>
    cases x with
    | none => simp [D2.targetFreeAlgebraEvalOverL, EigenspaceMatrixDatum.evR, D2.targetGeneratorMatrixOverL, EigenspaceMatrixDatum.generatorRankTwoMatrix, Algebra.algebraMap_eq_smul_one]
    | some i => simpa [D2.targetFreeAlgebraEvalOverL, EigenspaceMatrixDatum.evR, D2.targetGeneratorMatrixOverL, EigenspaceMatrixDatum.generatorRankTwoMatrix] using D.BM i n
  | mul a b ha hb =>
    rw [map_mul D.targetFreeAlgebraEvalOverL, map_mul D.evR, Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  | add a b ha hb =>
    rw [map_add D.targetFreeAlgebraEvalOverL, map_add D.evR, Matrix.add_mul, Matrix.mul_add, ha, hb]

section C3
variable (ψ : D.W →ₗ[F] D.W') (Ψ : Matrix (Fin D.w') (Fin D.w) F) (hΨ : ∀ v, (ψ v).1 = Ψ *ᵥ v.1)
  (h1 : D.N • (ψ ∘ₗ D.g none) = D.g' none ∘ₗ ψ) (h2 : ∀ j, ψ ∘ₗ D.g (some j) = D.g' (some j) ∘ₗ ψ)
include hΨ

abbrev D2.IntertwinerOverK : Matrix (Fin D.w') (Fin D.w) D.K := Ψ.map (algebraMap F D.K)
abbrev D2.IntertwinerOverL : Matrix (Fin D.w') (Fin D.w) L := Ψ.map (algebraMap F L)

include h1 in
theorem D2.intertwinerOverK_mulVec_mem_eigenspace (u : D.EigenspaceOverK) : D.IntertwinerOverK Ψ *ᵥ u.1 ∈ D.EK' := by
  have hQ : ∀ v : D.W, (D.P' * Ψ - (D.N : F) • (Ψ * D.P)) *ᵥ v.1 = 0 := by
    intro v
    have := congrArg Subtype.val (LinearMap.congr_fun h1 v)
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, D.gn', hΨ,
      ← Nat.cast_smul_eq_nsmul F, Submodule.coe_smul, hΨ, D.gn] at this
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← this,
      sub_self]
  have h := D.kill (D.P' * Ψ - (D.N : F) • (Ψ * D.P)) hQ u
  have hu := Module.End.mem_eigenspace_iff.mp u.2
  rw [Matrix.toLin'_apply] at hu
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  rw [Matrix.map_sub, Matrix.map_mul, Matrix.map_smul, Matrix.map_mul, Matrix.sub_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu, sub_eq_zero] at h
  rw [h, Matrix.mulVec_smul, D2.μ, mul_smul, Nat.cast_smul_eq_nsmul F, Nat.cast_smul_eq_nsmul D.K]
  all_goals intros; simp [Algebra.smul_def]

include h2 in
theorem D2.intertwinerOverK_mulVec_comm (i : D.ι) (u : D.EigenspaceOverK) : D.TargetMatrixOverK i *ᵥ (D.IntertwinerOverK Ψ *ᵥ u.1) = D.IntertwinerOverK Ψ *ᵥ (D.MKm i *ᵥ u.1) := by
  have hQ : ∀ v : D.W, (D.M' i * Ψ - Ψ * D.M i) *ᵥ v.1 = 0 := by
    intro v
    have := congrArg Subtype.val (LinearMap.congr_fun (h2 i) v)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, D.gs', hΨ, hΨ, D.gs] at this
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, this, sub_self]
  have h := D.kill (D.M' i * Ψ - Ψ * D.M i) hQ u
  rw [Matrix.map_sub, Matrix.map_mul, Matrix.map_mul, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, sub_eq_zero] at h
  exact h
  all_goals intros; simp

end C3

end PadicSections.G.EigenspaceIntertwinerData
