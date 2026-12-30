import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.CyclicCocycles
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SolutionDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SelmerBlockMultiplicativity
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinAllFields.EF.RankInduction₂

variable {n : ℕ} {R : Type} [CommRing R]

def blk (c k : ℕ) (a : MatrixVectorAlgebra n R) : MatrixVectorAlgebra k R := MatrixVectorAlgebra.mk (a.y.submatrix (sh c) (sh c)) (blockParameter₂ c k a.u)

theorem sh_val {c k : ℕ} (hck : c + k ≤ n) (i : Fin (k + 1)) : ((sh c i : Fin (n + 1)) : ℕ) = c + i := by
  have := i.2
  simp only [sh, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem blk_mul {c k : ℕ} (hck : c + k ≤ n) (a b : MatrixVectorAlgebra n R) : blk c k (a * b) = blk c k a * blk c k b := by
  have hv := sh_val (n := n) hck
  refine MatrixVectorAlgebra.ext ?_ fun j => ?_
  · ext i l
    simp only [blk, MatrixVectorAlgebra.mk_y, MatrixVectorAlgebra.mul_y, Matrix.submatrix_apply, orderMul_apply, cst_zero]
    symm
    refine Finset.sum_of_injOn (sh c) ?_ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_ ?_
    · intro x _ y _ hxy
      apply Fin.ext
      have := congrArg Fin.val hxy
      rw [hv, hv] at this
      omega
    · intro M _ hM
      have hi := hv i
      have hl := hv l
      have := i.2
      have := l.2
      rw [if_neg, zero_mul, zero_mul]
      intro hc
      apply hM
      have hM' : c ≤ M.1 ∧ M.1 - c < k + 1 := by
        simp only [Fin.le_def, hi, hl] at hc
        omega
      refine ⟨⟨M.1 - c, hM'.2⟩, Finset.mem_coe.2 (Finset.mem_univ _), Fin.ext ?_⟩
      rw [hv]
      simp only
      omega
    · intro m _
      have hi := hv i
      have hl := hv l
      have hm := hv m
      have hcond : (i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i) ↔
          ((sh c i : Fin (n + 1)) ≤ sh c m ∧ (sh c m : Fin (n + 1)) ≤ sh c l ∨
            (sh c l : Fin (n + 1)) ≤ sh c m ∧ (sh c m : Fin (n + 1)) ≤ sh c i) := by
        simp only [Fin.le_def, hi, hl, hm]
        omega
      by_cases h : i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i
      · rw [if_pos h, if_pos (hcond.1 h)]
      · rw [if_neg h, if_neg (fun h' => h (hcond.2 h'))]
  · have hj := j.2
    have hcj : c + (j : ℕ) < n := by omega
    have e1 : (sh c j.succ : Fin (n + 1)) = (⟨c + j, hcj⟩ : Fin n).succ := by
      apply Fin.ext; rw [hv]; simp
      omega
    have e2 : (sh c j.castSucc : Fin (n + 1)) = (⟨c + j, hcj⟩ : Fin n).castSucc := by
      apply Fin.ext; rw [hv]; simp
    simp only [blk, MatrixVectorAlgebra.mk_y, MatrixVectorAlgebra.mk_u, MatrixVectorAlgebra.mul_u, Matrix.submatrix_apply, blockParameter₂, dif_pos hcj, e1, e2]

end ArtinAllFieldsProofs.SelmerBlockMultiplicativity
