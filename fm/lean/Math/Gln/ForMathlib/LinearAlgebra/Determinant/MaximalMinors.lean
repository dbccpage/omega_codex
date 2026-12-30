import Gln.ForMathlib.Growth.Scale
import Gln.ForMathlib.LinearAlgebra.Determinant.Cramer
import Gln.ForMathlib.LinearAlgebra.SmallEntries.EntryBound
import Gln.ForMathlib.LinearAlgebra.Determinant.Pivoting
import Gln.ForMathlib.LinearAlgebra.PositiveForm.Determinant

open Matrix

namespace Matrix

variable {m n R S : Type*} [Fintype m] [DecidableEq m] [CommRing R] [CommRing S]

theorem maximalMinor_map {F : Type*} [FunLike F R S] [RingHomClass F R S] (φ : F)
    (A : Matrix m n R) : (A.map φ).maximalMinor = φ ∘ A.maximalMinor :=
  funext fun I ↦ ((φ : R →+* S).map_det (A.submatrix id I)).symm

theorem maximalMinor_mul (C : Matrix m m R) (A : Matrix m n R) :
    (C * A).maximalMinor = C.det • A.maximalMinor :=
  funext fun I ↦ det_mul C (A.submatrix id I)

theorem maximalMinor_ne_zero_iff {K : Type*} [Field K] {A : Matrix m n K} :
    A.maximalMinor ≠ 0 ↔ LinearIndependent K A.row :=
  Function.ne_iff.trans linearIndependent_iff_exists_det_ne_zero.symm

section Span

open Set Submodule

variable {K : Type*} [Field K] {A A' : Matrix m n K}

theorem exists_maximalMinor_eq_smul (le : span K (range A'.row) ≤ span K (range A.row)) :
    ∃ c : K, A'.maximalMinor = c • A.maximalMinor := by
  choose C eq using fun i ↦ (range_vecMulLinear A).ge (le (subset_span ⟨i, rfl⟩))
  exact ⟨_, (show of C * A = A' from funext eq) ▸ maximalMinor_mul ..⟩

end Span

end Matrix

variable {σ n R S : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] [CommRing S]

def Matrix.wedge (y : n → R) : (n → R) →ₗ[R] n × n → R :=
  .pi fun p ↦ y p.1 • .proj p.2 - y p.2 • .proj p.1

theorem Matrix.wedge_apply (y v : n → R) (p : n × n) :
    wedge y v p = y p.1 * v p.2 - y p.2 * v p.1 := rfl

theorem Matrix.wedge_smul_add (c a : R) (y v : n → R) :
    wedge (c • y) (c • v + a • y) = c ^ 2 • wedge y v := by
  ext p
  simp only [wedge_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

def frameMinor (y : n → R) (v : σ → n → R) : (σ → n × n) → R :=
  (of fun s ↦ wedge y (v s)).maximalMinor

theorem frameMinor_map {F : Type*} [FunLike F R S] [RingHomClass F R S] (φ : F) (y : n → R)
    (v : σ → n → R) : frameMinor (φ ∘ y) (fun s ↦ φ ∘ v s) = φ ∘ frameMinor y v := by
  rw [frameMinor, frameMinor, ← maximalMinor_map]
  congr 1
  ext s p
  simp [wedge_apply]

theorem _root_.LinearIndependent.exists_det_ne_zero_of_mem_span {K V ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι] {v w : ι → V}
    (hw : LinearIndependent K w) (mem : ∀ i, w i ∈ Submodule.span K (Set.range v)) :
    ∃ g : Matrix ι ι K, g.det ≠ 0 ∧ ∀ i, ∑ j, g i j • v j = w i := by
  choose g hg using fun i ↦ (Submodule.mem_span_range_iff_exists_fun K).1 (mem i)
  have rows : LinearIndependent K g := .of_comp (Fintype.linearCombination K v) <| by
    simpa [Function.comp_def, Fintype.linearCombination_apply, hg] using hw
  have unit : IsUnit (Matrix.of g) := Matrix.linearIndependent_row_iff_isUnit.1 rows
  exact ⟨.of g, ((Matrix.isUnit_iff_isUnit_det _).1 unit).ne_zero, hg⟩
