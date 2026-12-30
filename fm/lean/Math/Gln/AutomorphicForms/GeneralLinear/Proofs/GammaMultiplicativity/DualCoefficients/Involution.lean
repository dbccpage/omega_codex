import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.DualCoefficients.SignChange

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.DualFourierCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ GeneralLinearForms.Proofs₂.FourierCoefficientContinuity GeneralLinearForms.Proofs₂.MatrixBlockEmbedding

variable {R : Type} [CommRing R] {n m : ℕ}

def th (y : GL (Fin n) R) : GL (Fin n) R := wl n * transposeInverse₃ y * wl n

theorem th_mul (hw : InverseTransposeLongWeylRules) (x y : GL (Fin n) R) : th (x * y) = th x * th y := by
  obtain ⟨h1, -, h3, -⟩ := hw R n
  unfold th
  rw [(h1 x y).1]
  calc _ = wl n * transposeInverse₃ x * 1 * transposeInverse₃ y * wl n := by group
    _ = _ := by rw [← h3]; group

theorem th_one (hw : InverseTransposeLongWeylRules) : th (1 : GL (Fin n) R) = 1 := by
  have := th_mul hw (1 : GL (Fin n) R) 1
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem mul_longWeylElement_apply (A : Matrix (Fin n) (Fin n) R) (a b : Fin n) : (A * (wl n : GL (Fin n) R).val) a b = A a (Fin.rev b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev b)]
  · simp [wl, Matrix.one_apply]
  · intro c _ hc
    have : Fin.rev c ≠ b := fun e => hc (by rw [← e, Fin.rev_rev])
    simp [wl, Matrix.one_apply, this]
  · simp

theorem th_entry (y : GL (Fin n) R) (r s : Fin n) : (th y).val r s = y.inv (Fin.rev s) (Fin.rev r) := by
  have e1 : ∀ (A : Matrix (Fin n) (Fin n) R) a b, ((wl n : GL (Fin n) R).val * A) a b = A (Fin.rev a) b := fun A a b => by
    simp [wl, Matrix.mul_apply, Matrix.one_apply]
  unfold th
  rw [Units.val_mul, Units.val_mul, mul_longWeylElement_apply, e1]
  rfl

theorem blockDiagonal_one_eq_up (a : GL (Fin m) R) : (bl a (1 : GL (Fin 1) R) : GL (Fin (m + 1)) R) = up m.le_succ a := by
  apply Units.ext
  ext i j
  rw [up_entry]
  show (reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.val 0 0 (1 : GL (Fin 1) R).val)) i j = _
  rw [reindex_apply, submatrix_apply]
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;> refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
  · simp
  · simp [Fin.ext_iff]; omega
  · simp [Fin.ext_iff]; omega
  · simp [Fin.ext_iff, Matrix.one_apply]

theorem inverseTranspose_permutation (σ : Equiv.Perm (Fin n)) : transposeInverse₃ (pm σ : GL (Fin n) R) = pm σ := by
  apply Units.ext
  show ((1 : Matrix (Fin n) (Fin n) R).submatrix (Equiv.refl _) σ)ᵀ = (1 : Matrix (Fin n) (Fin n) R).submatrix σ (Equiv.refl _)
  rw [transpose_submatrix, transpose_one]

theorem sig (r : Fin (m + 1)) : ((finAddFlip.trans (finCongr (add_comm 1 m))) r).val = if r.val < m then 1 + r.val else 0 := by
  refine Fin.addCases (fun r' => ?_) (fun r' => ?_) r
  · simp; omega
  · simp

theorem wb_mul_longWeylElement : (wb m 1 * wl (m + 1) : GL (Fin (m + 1)) R) = up m.le_succ (wl m) := by
  apply Units.ext
  ext r s
  rw [up_entry, Units.val_mul, mul_longWeylElement_apply]
  show (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) ((finAddFlip.trans (finCongr (add_comm 1 m))) r) (Fin.rev s) = _
  have hs := sig r
  have hr := r.2
  have hs' := s.2
  rw [Matrix.one_apply]
  simp only [Fin.ext_iff, hs, Fin.val_rev]
  split_ifs with e1 e2 e3 <;> first | rfl | (exfalso; omega) | skip
  all_goals simp [wl, Matrix.one_apply, Fin.ext_iff] <;> omega

theorem th_nuA (hw : InverseTransposeLongWeylRules) (a : GL (Fin m) R) : th (nuA a : GL (Fin (m + 1)) R) = up m.le_succ (th a) := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := hw R (m + 1)
  have i1 : (wl (m + 1) : GL (Fin (m + 1)) R)⁻¹ = wl (m + 1) := inv_eq_of_mul_eq_one_left h3
  have i2 : (wl m : GL (Fin m) R)⁻¹ = wl m := inv_eq_of_mul_eq_one_left (hw R m).2.2.1
  have t1 : transposeInverse₃ (wb m 1 : GL (Fin (m + 1)) R) = wb m 1 := inverseTranspose_permutation _
  have t2 : transposeInverse₃ ((wb m 1 : GL (Fin (m + 1)) R)⁻¹) = (wb m 1)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← t1, ← (h1 _ _).1, t1, inv_mul_cancel]
    have := (h1 (1 : GL (Fin (m + 1)) R) 1).1
    rw [mul_one] at this
    exact mul_eq_left.1 this.symm
  have hP : ((wb m 1 * wl (m + 1) : GL (Fin (m + 1)) R))⁻¹ = wb m 1 * wl (m + 1) := by rw [wb_mul_longWeylElement, ← map_inv, i2]
  have hP' : (wl (m + 1) * (wb m 1)⁻¹ : GL (Fin (m + 1)) R) = wb m 1 * wl (m + 1) := by rw [← hP, _root_.mul_inv_rev, i1]
  unfold th nuA
  rw [(h1 _ _).1, (h1 _ _).1, t1, t2, blockDiagonal_one_eq_up, h5, map_mul, map_mul, ← wb_mul_longWeylElement]
  calc _ = (wl (m + 1) * (wb m 1)⁻¹) * up m.le_succ (transposeInverse₃ a) * (wb m 1 * wl (m + 1)) := by group
    _ = _ := by rw [hP']

def eB (m : ℕ) : Blk (m + 1) 1 ≃ Fin m where
  toFun P := ⟨m - P.1.2.val, by have := P.2; have := P.1.2.2; omega⟩
  invFun r := ⟨(0, ⟨m - r.val, by omega⟩), by have := r.2; simp; omega⟩
  left_inv P := by
    have := P.2; have := P.1.2.2
    refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · simp; omega
    · simp; omega
  right_inv r := Fin.ext (by have := r.2; simp; omega)

theorem th_uni (x : Fin m → R) : th (uni (x ∘ eB m) : GL (Fin (m + 1)) R) = col m (-x) := by
  apply Units.ext
  ext r s
  rw [th_entry, col_entry]
  show (1 - blk (x ∘ eB m) : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (Fin.rev s) (Fin.rev r) = _
  rw [Matrix.sub_apply, Matrix.one_apply, blk, Matrix.of_apply]
  have hr := r.2
  have hs := s.2
  have e0 : (Fin.rev s = Fin.rev r) ↔ r = s := by rw [Fin.rev_inj]; exact eq_comm
  simp only [e0]
  by_cases h : r.val < m ∧ s.val = m
  · rw [dif_pos h, dif_pos (by simp only [Fin.val_rev]; omega), sub_eq_add_neg]
    congr 2
    simp only [Function.comp_apply, eB, Equiv.coe_fn_mk, Pi.neg_apply, Fin.val_rev]
    congr 2
    omega
  · rw [dif_neg h, dif_neg (by simp only [Fin.val_rev]; omega), sub_zero, add_zero]

end GeneralLinearForms.Proofs₂.DualFourierCoefficients
