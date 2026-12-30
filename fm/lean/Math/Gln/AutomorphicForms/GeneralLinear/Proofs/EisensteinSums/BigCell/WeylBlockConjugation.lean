import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.UnipotentCoefficientColumns

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BlockWeylConjugation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

variable {R : Type} [CommRing R] {i l : ℕ}

def sg (i l : ℕ) : Equiv.Perm (Fin (i + l)) := finAddFlip.trans (finCongr (add_comm l i))

theorem conj_val (M : GL (Fin (i + l)) R) : ((wb i l)⁻¹ * M * wb i l : GL (Fin (i + l)) R).val = M.val.submatrix (sg i l).symm (sg i l).symm := by
  have e1 : ((wb i l : GL (Fin (i + l)) R)⁻¹).val = (1 : Matrix _ _ R).submatrix (Equiv.refl _) (sg i l) := rfl
  have e2 : (wb i l : GL (Fin (i + l)) R).val = (1 : Matrix _ _ R).submatrix (sg i l) (Equiv.refl _) := rfl
  rw [Units.val_mul, Units.val_mul, e1, e2]
  ext r s
  simp only [mul_apply, submatrix_apply, one_apply, Equiv.refl_apply]
  rw [Finset.sum_eq_single ((sg i l).symm s)]
  · rw [Finset.sum_eq_single ((sg i l).symm r)]
    · simp
    · intro b _ hb
      have : r ≠ sg i l b := fun e => hb (by rw [e]; simp)
      simp [this]
    · simp
  · intro b _ hb
    have : sg i l b ≠ s := fun e => hb (by rw [← e]; simp)
    simp [this]
  · simp

theorem key (r : Fin (i + l)) : finSumFinEquiv.symm ((sg i l).symm r) =
    if h : r.val < l then (Sum.inr ⟨r.val, h⟩ : Fin i ⊕ Fin l) else Sum.inl ⟨r.val - l, by omega⟩ := by
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  split_ifs with h
  · apply Fin.ext
    simp only [sg, Equiv.trans_apply, finSumFinEquiv_apply_right, finAddFlip_apply_natAdd, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
  · apply Fin.ext
    simp only [sg, Equiv.trans_apply, finSumFinEquiv_apply_left, finAddFlip_apply_castAdd, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
    omega

theorem ent (a : GL (Fin i) R) (d : GL (Fin l) R) (r s : Fin (i + l)) : ((wb i l)⁻¹ * bl a d * wb i l : GL (Fin (i + l)) R).val r s =
    if hr : r.val < l then (if hs : s.val < l then d.val ⟨r.val, hr⟩ ⟨s.val, hs⟩ else 0)
    else (if hs : s.val < l then 0 else a.val ⟨r.val - l, by omega⟩ ⟨s.val - l, by omega⟩) := by
  rw [conj_val]
  simp only [bl, submatrix_apply, reindex_apply, key]
  split_ifs <;> simp

theorem column_val_apply {n : ℕ} (p : ℕ) (x : Fin p → R) (r s : Fin n) : (RankinSelbergDefinitions.col p x : GL (Fin n) R).val r s =
    if h : r.val < p ∧ s.val = p then x ⟨r.val, h.1⟩ else if r = s then 1 else 0 := by
  simp only [RankinSelbergDefinitions.col, uni, blk, Matrix.add_apply, Matrix.one_apply, of_apply]
  by_cases h1 : r.val < p ∧ p ≤ s.val
  · by_cases h2 : s.val = p
    · have : r ≠ s := fun e => by rw [e] at h1; omega
      simp [h1, h2, this, h1.1]
    · have : r ≠ s := fun e => by rw [e] at h1; omega
      simp [h1, h2, this]
  · have : ¬ (r.val < p ∧ s.val = p) := fun e => h1 ⟨e.1, e.2.ge⟩
    simp [h1, this]

theorem main : ReductionTheory.St_mat → WeylConjugateBlockSwap := by
  intro hm R _ i l
  refine ⟨fun a d => ?_, fun j x hj => ?_⟩
  · apply Units.ext; ext r s
    have e0 : (nuA a * up (Nat.le_add_left l i) d : GL (Fin (i + l)) R) = (wb i l)⁻¹ * bl a 1 * wb i l * ((wb i l)⁻¹ * bl 1 d * wb i l) := by
      congr 1
      apply Units.ext; ext r s
      rw [ent, ((hm R (i + l)).up l (Nat.le_add_left l i) d).2.2.2.2 r s]
      by_cases hr : r.val < l <;> by_cases hs : s.val < l
      · simp [hr, hs]
      · have : r ≠ s := fun e => hs (e ▸ hr)
        simp [hr, hs, this]
      · have : r ≠ s := fun e => hr (e ▸ hs)
        simp [hr, hs, this]
      · simp [hr, hs, one_apply, Fin.ext_iff]; congr 1; apply propext; omega
    have e1 : (bl a d : GL (Fin (i + l)) R) = bl a 1 * bl 1 d := by
      apply Units.ext; simp [bl, fromBlocks_multiply]
    rw [e0, e1]; congr 2; group
  · apply Units.ext; ext r s
    rw [nuA, ent, column_val_apply]
    by_cases hr : r.val < l <;> by_cases hs : s.val < l
    · have : ¬ (r.val < l + j ∧ s.val = l + j) := fun e => by omega
      simp [hr, hs, this, one_apply, Fin.ext_iff]
    · by_cases h2 : s.val = l + j
      · simp [hr, hs, h2, eL, Nat.lt_add_right j hr, not_le.2 hr]
      · have : r ≠ s := fun e => hs (e ▸ hr)
        simp [hr, hs, h2, this]
    · have h3 : ¬ (r.val < l + j ∧ s.val = l + j) := fun e => by omega
      have : r ≠ s := fun e => hr (e ▸ hs)
      simp [hr, hs, h3, this]
    · rw [dif_neg hr, dif_neg hs, column_val_apply]
      by_cases h2 : r.val < l + j ∧ s.val = l + j
      · have h4 : r.val - l < j ∧ s.val - l = j := by omega
        simp [h2, h4, eL, not_lt.1 hr]
      · have h4 : ¬ (r.val - l < j ∧ s.val - l = j) := by omega
        simp only [h2, h4, dif_neg, not_false_eq_true, Fin.ext_iff]
        congr 1; apply propext; omega

end GeneralLinearForms.Proofs₂.BlockWeylConjugation
