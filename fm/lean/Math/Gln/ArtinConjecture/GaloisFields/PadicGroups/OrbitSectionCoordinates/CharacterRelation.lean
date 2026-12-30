import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitSectionCoordinates.SuperdiagonalVanishing
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.ThetaBlockAlgebra
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.QuadraticExtensionCoordinates (re im)

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} {Q : QL G}
variable {n r : ℕ} {h : r ≤ n} {j L : ℕ}
variable (hrj : r < j) (hjn : j < n)
include hrj hjn

theorem superdiagonalSum_neg_productBlocks_eq_neg_sum (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) :
    sd Q (bl h 0 0 0 (-(ProductLowerRightBlock Q h j L q * (Rb Q h j x * ProductUpperRightBlock Q h j L q)))) = -(∑ i, x i * pz Q h j L hrj hjn q i) := by
  rw [sd_single Q _ ⟨j - 1, by omega⟩ ⟨j, hjn⟩ (by simp only []; omega)]
  · rw [bl_apply_lower_right h _ _ _ _ _ _ (by simp only []; omega) (by simp only []; omega), Matrix.neg_apply, Matrix.mul_apply,
      Finset.sum_eq_single ⟨j - 1 - r, by omega⟩]
    · rw [productLowerRightBlock_diag hrj, one_mul, Matrix.mul_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Rb, lowerLeftBlock_rowUnipotent_apply, if_pos (by simp only []; omega)]
      rfl
    · intro t _ ht
      rw [Matrix.mul_apply, Finset.sum_eq_zero, mul_zero]
      intro i _
      rw [rowBlock_apply_eq_zero_of_ne hrj x t i (fun e => ht (Fin.ext (by simp only []; omega))), zero_mul]
    · simp
  · intro i c hic hi
    rw [bl_apply_eq_dite _ _ _ _ i c hic]
    split_ifs with hc hi'
    · rfl
    · rfl
    · rw [Matrix.neg_apply, neg_eq_zero]
      refine productLowerRight_mul_mul_productUpperRight_eq_zero hrj x q _ _ ?_
      by_contra hh
      exact hi (Fin.ext (by simp only [not_or, not_lt, not_le] at hh ⊢; omega))

theorem superdiagonalSum_schurComplementBlock_mem_range (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) :
    sd Q (bl h 0 0 0 (-(StabiliserNilpotentPartMap Q h j L x q * SchurComplementBlock Q h j L x q))) ∈ Q.e.f.range := by
  refine sd_range Q _ fun i c hic => ?_
  rw [bl_apply_eq_dite _ _ _ _ i c hic]
  split_ifs with hc hi
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · rw [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨c.val - r, by omega⟩, Yt_diag_eq_one hrj, mul_one]
    · exact ⟨-(StabiliserNilpotentPart Q h j L x q ⟨i.val - r, by omega⟩ ⟨c.val - r, by omega⟩), by simp [StabiliserNilpotentPartMap]⟩
    · intro t _ ht
      by_cases h1 : t.val + r < j
      · rw [Hm_eq_zero_of_col_lt hrj x q _ t h1, zero_mul]
      · by_cases h2 : j ≤ i.val - r + r
        · rw [Hm_eq_zero_of_le_row hrj x q _ t h2, zero_mul]
        · have h3 : t.val ≠ c.val - r := fun e => ht (Fin.ext e)
          rw [Yt_eq_zero_below_diagonal hrj x q t _ (by rw [Fin.lt_def]; simp only []; omega), mul_zero]
    · simp

theorem psi_rel (hL : j + r = n + L) (h2r : 2 * r < n) (x : Fin r → Q.x.K) (q : (Fin L → Q.y.K) × Q.SectionCoordinates n r (j - 1)) :
    conj (Q.inertSuperdiagonalCharacter (Q.uP n r (j - 1) q.2)) =
      (Q.Dx.ψ (-(∑ i, x i * pz Q h j L hrj hjn q i)) : ℂ) * conj (Q.inertSuperdiagonalCharacter (Q.uP n r j (pJ Q h j L hrj hjn x q))) := by
  obtain ⟨c, hc⟩ := superdiagonalSum_schurComplementBlock_mem_range hrj hjn x q
  rw [character_eq_psi_superdiagonalSum, character_eq_psi_superdiagonalSum Q (Q.uP n r j _), hDelta hrj hjn hL h2r x q, sd_add, sd_add, sd_add, superdiagonalSum_blockMatrix_sub_eq_zero hrj hjn,
    superdiagonalSum_neg_productBlocks_eq_neg_sum hrj hjn, ← hc, add_zero, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, Q.triv, mul_one]
  simp only [Circle.coe_mul, map_mul]
  have hv : ∀ v : Circle, (v : ℂ) * conj (v : ℂ) = 1 := fun v => by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  rw [mul_comm (conj _) (conj _), ← mul_assoc, hv, one_mul]

end ArtinGaloisProofs.ThetaBlockAlgebra
