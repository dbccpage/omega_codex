import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.JacquetIntegrals.UnipotentReindexing

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetUnipotentFactorization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

variable {n₁ n₂ : ℕ}

theorem longElement_apply {n : ℕ} (a b : Fin n) : (wl n : GL (Fin n) ℝ).val a b = if a.val + b.val + 1 = n then 1 else 0 := by
  show (1 : Matrix (Fin n) (Fin n) ℝ) (Fin.rev a) b = _
  rw [Matrix.one_apply]
  refine if_congr ?_ rfl rfl
  rw [Fin.ext_iff, Fin.val_rev]; omega

def τ (n₁ n₂ : ℕ) : Fin (n₁ + n₂) ≃ Fin (n₁ + n₂) := finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans (ε n₁ n₂))
theorem τ_apply (s : Fin n₁ ⊕ Fin n₂) : τ n₁ n₂ (finSumFinEquiv s) = ε n₁ n₂ s.swap := by simp [τ]
theorem τ_symm (t : Fin n₂ ⊕ Fin n₁) : (τ n₁ n₂).symm (ε n₁ n₂ t) = finSumFinEquiv t.swap := by simp [τ]

theorem wQ_val_eq_one_submatrix : (blockSwap₃ n₁ n₂).val = (1 : Matrix _ _ ℝ).submatrix (τ n₁ n₂) (Equiv.refl _) := by
  have h : (bl (wl n₁) (wl n₂) : GL (Fin (n₁ + n₂)) ℝ).val * (1 : Matrix _ _ ℝ).submatrix (τ n₁ n₂) (Equiv.refl _) = (wl (n₁ + n₂) : GL _ ℝ).val := by
    rw [Matrix.mul_submatrix_one]
    ext x y
    obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := n₁) (n := n₂)).surjective x
    obtain ⟨t, rfl⟩ := (ε n₁ n₂).surjective y
    rw [submatrix_apply, Function.comp_apply, Equiv.refl_apply, τ_symm, id, longElement_apply]
    rcases s with a | a <;> rcases t with b | b
    · simp only [Sum.swap_inl, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, GeneralLinearForms.Proofs₂.JacquetIntegralConvergence.blockDiag_castAdd_natAdd, ε_l, Fin.val_castAdd]
      rw [if_neg (by omega)]
    · simp only [Sum.swap_inr, finSumFinEquiv_apply_left, GeneralLinearForms.Proofs₂.JacquetIntegralConvergence.blockDiag_castAdd_castAdd₃, ε_r, Fin.val_castAdd, longElement_apply]
      exact if_congr (by omega) rfl rfl
    · simp only [Sum.swap_inl, finSumFinEquiv_apply_right, GeneralLinearForms.Proofs₂.JacquetIntegralConvergence.blockDiag_natAdd_natAdd₃, ε_l, Fin.val_natAdd, longElement_apply]
      exact if_congr (by omega) rfl rfl
    · simp only [Sum.swap_inr, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, GeneralLinearForms.Proofs₂.JacquetIntegralConvergence.blockDiag_natAdd_castAdd₃, ε_r, Fin.val_natAdd]
      rw [if_neg (by omega)]
  unfold blockSwap₃
  rw [Units.val_mul, ← h, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

theorem blockDiag_mul_lowerBlock_val (a : GL (Fin n₁) ℝ) (d : GL (Fin n₂) ℝ) (v : Fin n₂ → Fin n₁ → ℝ) :
    (bl a d * lo v).val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.val 0 (d.val * of v) d.val) := by
  simp [bl, lo, fromBlocks_multiply]

theorem key (z : Z n₁ n₂) : blockSwap₃ n₁ n₂ * nN (F z) = bl (nN z.1.1) (nN z.1.2) * lo z.2 * blockSwap₃ n₁ n₂ := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, blockDiag_mul_lowerBlock_val, wQ_val_eq_one_submatrix, nN_F, Matrix.mul_submatrix_one, Matrix.one_submatrix_mul]
  ext x y
  obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := n₁) (n := n₂)).surjective x
  obtain ⟨t, rfl⟩ := (ε n₁ n₂).surjective y
  simp only [submatrix_apply, Function.comp_apply, Equiv.refl_apply, Equiv.refl_symm, τ_symm, τ_apply, id, reindex_apply, Equiv.symm_apply_apply]
  rcases s with a | a <;> rcases t with b | b <;> rfl

theorem id_F (z : Z n₁ n₂) : wl (n₁ + n₂) * nN (F z) = bl (wl n₁ * nN z.1.1) (wl n₂ * nN z.1.2) * lo z.2 * blockSwap₃ n₁ n₂ := by
  have h : (wl (n₁ + n₂) : GL _ ℝ) = bl (wl n₁) (wl n₂) * blockSwap₃ n₁ n₂ := by unfold blockSwap₃; rw [mul_inv_cancel_left]
  rw [← GeneralLinearForms.Proofs₂.JacquetIntegralConvergence.blockDiag_mul₃, mul_assoc (bl (wl n₁) (wl n₂)), mul_assoc (bl (wl n₁) (wl n₂)), ← key, ← mul_assoc, ← h]

theorem sum_ε (f : Fin (n₁ + n₂) → Fin (n₁ + n₂) → ℝ) : ∑ a, ∑ b, f a b = ∑ s, ∑ t, f (ε n₁ n₂ s) (ε n₁ n₂ t) := by
  rw [← Equiv.sum_comp (ε n₁ n₂)]
  exact Finset.sum_congr rfl fun s _ => (Equiv.sum_comp (ε n₁ n₂) _).symm

theorem sup_F (z : Z n₁ n₂) : sup 0 (nN (F z)) = sup 0 (nN z.1.1) + sup 0 (nN z.1.2) + lowerLeftEntry z.2 := by
  have e : sup 0 (nN (F z)) = ∑ s, ∑ t, if (ε n₁ n₂ s).val + 1 = (ε n₁ n₂ t).val then UnipotentBlockMatrix z s t else 0 := by
    unfold sup; rw [sum_ε, nN_F]; simp
  have h11 : (∑ a : Fin n₂, ∑ b : Fin n₂, if a.val + 1 = b.val then UnipotentBlockMatrix z (Sum.inl a) (Sum.inl b) else 0) = sup 0 (nN z.1.2) := by
    simp [sup, UnipotentBlockMatrix]
  have h22 : (∑ a : Fin n₁, ∑ b : Fin n₁, if n₂ + a.val + 1 = n₂ + b.val then UnipotentBlockMatrix z (Sum.inr a) (Sum.inr b) else 0) = sup 0 (nN z.1.1) := by
    unfold sup
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => if_congr (by omega) rfl rfl
  have h21 : (∑ a : Fin n₁, ∑ b : Fin n₂, if n₂ + a.val + 1 = b.val then UnipotentBlockMatrix z (Sum.inr a) (Sum.inl b) else 0) = 0 := by
    simp [UnipotentBlockMatrix]
  have h12 : (∑ a : Fin n₂, ∑ b : Fin n₁, if a.val + 1 = n₂ + b.val then UnipotentBlockMatrix z (Sum.inl a) (Sum.inr b) else 0) = lowerLeftEntry z.2 := by
    unfold lowerLeftEntry
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : a.val + 1 = n₂ ∧ b.val = 0
    · rw [if_pos h, if_pos (by omega)]
      show ((nN z.1.2 : GL (Fin n₂) ℝ).val * of z.2) a b = _
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · have := GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.nN_uni z.1.2 a a le_rfl
        rw [this, if_pos rfl, one_mul]; rfl
      · intro c _ hc
        have := GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.nN_uni z.1.2 a c (Fin.le_def.2 (by have := c.2; omega))
        rw [this, if_neg (Ne.symm hc), zero_mul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h, if_neg (by have := a.2; omega)]
  rw [e, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, ε_l, ε_r]
  rw [h11, h12, h21, h22]; ring

theorem main : UnipotentRadicalCoordinates := by
  intro μ hσ hμ n₁ n₂
  refine ⟨((P n₁ n₂).symm.trans (ShE n₁ n₂).symm).trans (Q n₁ n₂), ?_, ?_⟩
  · exact (mp_Q μ).comp (((mp_Sh μ hμ).symm _).comp ((mp_P μ).symm _))
  · intro y
    obtain ⟨z, rfl⟩ : ∃ z, y = F z := ⟨((P n₁ n₂).symm.trans (ShE n₁ n₂).symm).trans (Q n₁ n₂) y, by simp [F]⟩
    have hz : ((P n₁ n₂).symm.trans (ShE n₁ n₂).symm).trans (Q n₁ n₂) (F z) = z := by simp [F]
    rw [hz]
    exact ⟨id_F z, sup_F z⟩

end GeneralLinearForms.Proofs₂.JacquetUnipotentFactorization
