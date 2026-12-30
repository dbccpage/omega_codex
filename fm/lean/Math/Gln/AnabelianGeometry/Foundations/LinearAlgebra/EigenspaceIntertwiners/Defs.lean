import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.EigenspaceIntertwiners.ScalarExtension
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.EigenspaceIntertwiners.MinpolyKernelDimension
noncomputable section
open Polynomial IntermediateField Matrix

namespace PadicSections.G.EigenspaceIntertwinerData
open PadicSections.G.MinpolyKernelDimension

structure D1 (F L : Type) [Field F] [Field L] [Algebra F L] where
  θ : L
  hθ : IsIntegral F θ
  ι : Type
  w : ℕ
  P : Matrix (Fin w) (Fin w) F
  M : ι → Matrix (Fin w) (Fin w) F
  cm : ∀ i, M i * P = P * M i
  g : Option ι → Module.End F (LinearMap.ker (aeval (Matrix.toLin' P) (minpoly F θ)))
  gn : ∀ v, (g none v).1 = P *ᵥ v.1
  gs : ∀ i v, (g (some i) v).1 = M i *ᵥ v.1
  hW : Module.finrank F (LinearMap.ker (aeval (Matrix.toLin' P) (minpoly F θ))) = 2 * (minpoly F θ).natDegree
  hA : Module.finrank F (Algebra.adjoin F (Set.range g)) = 4 * (minpoly F θ).natDegree

variable {F L : Type} [Field F] [Field L] [Algebra F L] (D : D1 F L)

abbrev D1.W := LinearMap.ker (aeval (Matrix.toLin' D.P) (minpoly F D.θ))
abbrev D1.K : IntermediateField F L := F⟮D.θ⟯
abbrev D1.d : ℕ := (minpoly F D.θ).natDegree
abbrev D1.t : D.K := AdjoinSimple.gen F D.θ
abbrev D1.OperatorMatrixOverK : Matrix (Fin D.w) (Fin D.w) D.K := D.P.map (algebraMap F D.K)
abbrev D1.EigenspaceOverK : Submodule D.K (Fin D.w → D.K) := Module.End.eigenspace (Matrix.toLin' D.OperatorMatrixOverK) D.t

instance D1.fdK : FiniteDimensional F D.K := adjoin.finiteDimensional D.hθ

theorem D1.d_pos : 0 < D.d := minpoly.natDegree_pos D.hθ

theorem functionalOnVector_toLin_pow {n : ℕ} (K : IntermediateField F L) [FiniteDimensional F K] (Q : Matrix (Fin n) (Fin n) F)
    (u : Fin n → K) (k : ℕ) :
    lv K n ((Matrix.toLin' (Q.map (algebraMap F K)) ^ k) u) = (Matrix.toLin' Q ^ k) (lv K n u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, Matrix.toLin'_apply,
      lv_map_mulVec, ih, Matrix.toLin'_apply]

theorem lv_aeval_map {n : ℕ} (K : IntermediateField F L) [FiniteDimensional F K] (Q : Matrix (Fin n) (Fin n) F)
    (p : F[X]) (u : Fin n → K) :
    lv K n (aeval (Matrix.toLin' (Q.map (algebraMap F K))) (p.map (algebraMap F K)) u) =
      aeval (Matrix.toLin' Q) p (lv K n u) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, Polynomial.aeval_add, Polynomial.aeval_add, LinearMap.add_apply,
      LinearMap.add_apply, LinearMap.map_add, hp, hq]
  | monomial k c =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, Module.End.mul_apply,
      Module.End.mul_apply, Module.algebraMap_end_apply, Module.algebraMap_end_apply, algebraMap_smul,
      LinearMap.map_smul, functionalOnVector_toLin_pow]

theorem eig_pow {K : Type} [Field K] {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (μ : K) (u : Fin n → K)
    (hu : u ∈ Module.End.eigenspace (Matrix.toLin' B) μ) (k : ℕ) : (Matrix.toLin' B ^ k) u = μ ^ k • u := by
  rw [Module.End.mem_eigenspace_iff] at hu
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, LinearMap.map_smul, hu, smul_smul, pow_succ]

theorem D1.lv_mem_W (u : D.EigenspaceOverK) : lv D.K D.w u.1 ∈ D.W := by
  rw [LinearMap.mem_ker, ← lv_aeval_map]
  have h := Module.End.mem_eigenspace_iff.mp u.2
  have e : aeval (Matrix.toLin' D.OperatorMatrixOverK) ((minpoly F D.θ).map (algebraMap F D.K)) u.1 = 0 := by
    by_cases hu : u.1 = 0
    · rw [hu, map_zero]
    · have hev : Module.End.HasEigenvector (Matrix.toLin' D.OperatorMatrixOverK) D.t u.1 := ⟨u.2, hu⟩
      rw [Module.End.aeval_apply_of_hasEigenvector hev, eval_map, ← aeval_def,
        ← IntermediateField.minpoly_gen, minpoly.aeval, zero_smul]
  rw [e, map_zero]

def D1.EigenspaceToSubspace : D.EigenspaceOverK →ₗ[F] D.W where
  toFun u := ⟨lv D.K D.w u.1, D.lv_mem_W u⟩
  map_add' u v := by
    apply Subtype.ext
    simp only [Submodule.coe_add, LinearMap.map_add]
  map_smul' c u := by
    apply Subtype.ext
    show lv D.K D.w (c • u.1) = c • lv D.K D.w u.1
    exact LinearMap.map_smul _ _ _

theorem D1.Lm_apply (u : D.EigenspaceOverK) : (D.EigenspaceToSubspace u).1 = lv D.K D.w u.1 := rfl

theorem D1.lv_t_pow_smul (u : D.EigenspaceOverK) (k : ℕ) : lv D.K D.w (D.t ^ k • u.1) = (Matrix.toLin' D.P ^ k) (lv D.K D.w u.1) := by
  rw [← eig_pow D.OperatorMatrixOverK D.t u.1 u.2 k, functionalOnVector_toLin_pow]

theorem D1.Lm_inj : Function.Injective D.EigenspaceToSubspace := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  have h0 : lv D.K D.w u.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hu)
  have : u.1 = 0 := eq_zero_of_functional_mul_pow_eq_zero D.hθ u.1 fun k => by
    show lv D.K D.w (D.t ^ k • u.1) = 0
    rw [D.lv_t_pow_smul, h0, map_zero]
  exact Subtype.ext this

theorem D1.finrank_eigenspaceOverK : Module.finrank D.K D.EigenspaceOverK = 2 := by
  have h1 := finrank_ker_minpoly_le_mul_finrank_eigenspace D.P D.K D.θ (mem_adjoin_simple_self F D.θ) D.hθ (adjoin.finrank D.hθ)
  have h2 : Module.finrank F D.EigenspaceOverK ≤ Module.finrank F D.W := LinearMap.finrank_le_finrank_of_injective D.Lm_inj
  have h3 : Module.finrank F D.K * Module.finrank D.K D.EigenspaceOverK = Module.finrank F D.EigenspaceOverK :=
    Module.finrank_mul_finrank F D.K D.EigenspaceOverK
  rw [adjoin.finrank D.hθ] at h3
  have hW := D.hW
  have hd := D.d_pos
  change Module.finrank F D.W ≤ D.d * Module.finrank D.K D.EigenspaceOverK at h1
  change Module.finrank F D.W = 2 * D.d at hW
  change D.d * Module.finrank D.K D.EigenspaceOverK = Module.finrank F D.EigenspaceOverK at h3
  rw [hW] at h1 h2
  rw [← h3] at h2
  have h4 : 2 ≤ Module.finrank D.K D.EigenspaceOverK := by
    by_contra h; push Not at h
    have : D.d * Module.finrank D.K D.EigenspaceOverK ≤ D.d * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have h5 : Module.finrank D.K D.EigenspaceOverK ≤ 2 := by
    by_contra h; push Not at h
    have : D.d * 3 ≤ D.d * Module.finrank D.K D.EigenspaceOverK := Nat.mul_le_mul_left _ (by omega)
    omega
  omega

theorem D1.finrank_base_eigenspaceOverK : Module.finrank F D.EigenspaceOverK = 2 * D.d := by
  rw [← Module.finrank_mul_finrank F D.K D.EigenspaceOverK, D.finrank_eigenspaceOverK, adjoin.finrank D.hθ, mul_comm]

instance D1.finiteDimensional_eigenspace : FiniteDimensional F D.EigenspaceOverK := Module.Finite.trans D.K D.EigenspaceOverK

def D1.EigenspaceEquivSubspace : D.EigenspaceOverK ≃ₗ[F] D.W :=
  LinearEquiv.ofBijective D.EigenspaceToSubspace ⟨D.Lm_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [D.finrank_base_eigenspaceOverK, D.hW])).mp D.Lm_inj⟩

theorem D1.Le_apply (u : D.EigenspaceOverK) : D.EigenspaceEquivSubspace u = D.EigenspaceToSubspace u := LinearEquiv.ofBijective_apply _ _

end PadicSections.G.EigenspaceIntertwinerData
