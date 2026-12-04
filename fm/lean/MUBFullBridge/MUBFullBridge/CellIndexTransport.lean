import MUBFullBridge.MidpointBraRounding
import MUBFullBridge.ExteriorPerturbation
import MUBFullBridge.WitnessStageLower

/-!
# Coordinate conventions for deposited matrices

Complex coordinates use the six upper entries followed by the six lower
entries. The bra rows are ordered by candidate and then by symplectic row.
The 28 exterior coordinates appear in lexicographic order of increasing pairs.
The reindexing identities retain the Euclidean norm and the actual matrix map.
-/
namespace MUBFullBridge.CellIndexTransport
open MatrixEvidence MidpointBraRounding WitnessStages ExteriorPerturbation
open WithLp
open scoped Matrix.Norms.L2Operator
noncomputable section

def pairSlot (p : Pair 8) : Fin 28 :=
  ⟨wedgeIndex p.val.1.val p.val.2.val, by revert p; decide +kernel⟩

def pairEquiv : Pair 8 ≃ Fin 28 :=
  Equiv.ofBijective pairSlot (by
    constructor
    · intro x y; revert x y; decide +kernel
    · intro i; revert i; decide +kernel)

def braEquiv : Fin 4 ≃ Bool × Bool :=
  Equiv.ofBijective rowLabel (by
    constructor
    · intro x y; revert x y; decide +kernel
    · intro i; revert i; decide +kernel)

def ketEquiv : Fin 12 ≃ Fin 6 ⊕ Fin 6 := (finSumFinEquiv (m := 6) (n := 6)).symm

theorem ket_equiv_label (j : Fin 12) : ketEquiv j = colLabel j := by
  revert j; decide +kernel

variable {α β γ δ : Type*}

/-- Transport an array along an explicit finite coordinate equivalence. -/
def revec (e : α ≃ β) (x : Vec α) : Vec β := toLp 2 fun i => x (e.symm i)

theorem revec_symm (e : α ≃ β) (x : Vec α) : revec e.symm (revec e x) = x := by
  ext i; simp [revec]

theorem revec_norm [Fintype α] [Fintype β] (e : α ≃ β) (x : Vec α) : ‖revec e x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq]
  exact e.symm.sum_comp (fun i => ‖x i‖^2)

theorem submatrix_apply [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix γ α ℂ) (e : γ ≃ δ) (f : α ≃ β) (x : Vec α) :
    (A.submatrix e.symm f.symm).toEuclideanLin (revec f x) = revec e (A.toEuclideanLin x) := by
  ext i
  exact f.symm.sum_comp (fun j => A (e.symm i) j * x j)

private theorem submatrix_norm_le [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] (A : Matrix γ α ℂ) (e : γ ≃ δ) (f : α ≃ β) :
    ‖A.submatrix e.symm f.symm‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro x
  let y := revec f.symm x
  have hx : revec f y = x := revec_symm f.symm x
  change ‖(A.submatrix e.symm f.symm).toEuclideanLin x‖ ≤ _
  rw [← hx, submatrix_apply, revec_norm, revec_norm]
  exact A.l2_opNorm_mulVec y

theorem submatrix_norm [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] (A : Matrix γ α ℂ) (e : γ ≃ δ) (f : α ≃ β) :
    ‖A.submatrix e.symm f.symm‖ = ‖A‖ := by
  apply le_antisymm (submatrix_norm_le A e f)
  have h := submatrix_norm_le (A.submatrix e.symm f.symm) e.symm f.symm
  simpa [Matrix.submatrix_submatrix] using h

theorem submatrix_surjective [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix γ α ℂ) (e : γ ≃ δ) (f : α ≃ β) (h : Function.Surjective A.toEuclideanLin) :
    Function.Surjective (A.submatrix e.symm f.symm).toEuclideanLin := by
  intro y
  obtain ⟨x, hx⟩ := h (revec e.symm y)
  exact ⟨revec f x, by rw [submatrix_apply, hx]; exact revec_symm e.symm y⟩

/-- A spanning stage also supplies an explicit rectangular matrix. Its error
bound in operator norm applies to all coordinates simultaneously. -/
theorem stage_matrix {m n k : Nat} (A : Matrix (Fin m) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin k) ℂ) {err stretch : ℝ} (he : 0 ≤ err)
    (h : SpanningStage A B err stretch) :
    0 < stretch ∧ Function.Surjective A.toEuclideanLin ∧
      ∃ U : Matrix (Fin n) (Fin k) ℂ,
        (∀ x, A.toEuclideanLin (U.toEuclideanLin x) = 0) ∧
        ‖U-B‖ ≤ err ∧ ∀ x, stretch * ‖x‖ ≤ ‖U.toEuclideanLin x‖ := by
  obtain ⟨hs,hA,T,hker,herr,hlo⟩ := h
  let U := Matrix.toEuclideanLin.symm T
  have hU : U.toEuclideanLin = T := Matrix.toEuclideanLin.apply_symm_apply T
  refine ⟨hs,hA,U,by simpa only [hU] using hker,?_,by simpa only [hU] using hlo⟩
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ he
  intro x
  change ‖(Matrix.toEuclideanLin (U-B)) x‖ ≤ _
  rw [map_sub, LinearMap.sub_apply, hU]
  exact herr x

#print axioms submatrix_norm
#print axioms stage_matrix
end
end MUBFullBridge.CellIndexTransport
