import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InductionInStages.BigCellCoordinates
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.OppositeCell
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.JacquetIntegrals.UnipotentBlockDecomposition

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.OpenCellBlockCoordinates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.CellBlockDeterminant

variable {i l : ℕ}

lemma modulus_pos_real {a : ℝ} (ha : a ≠ 0) : 0 < md a := by
  unfold md; exact pow_pos (norm_pos_iff.mpr ha) _

lemma mp_mul (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (z : ℂ) : mp (a * b) z = mp a z * mp b z := by
  unfold mp
  have : md (a * b) = md a * md b := by simp [md, mul_pow]
  rw [this, Real.log_mul (modulus_pos_real ha).ne' (modulus_pos_real hb).ne', ← Complex.exp_add]
  push_cast; ring_nf

lemma mp_one (z : ℂ) : mp (1 : ℝ) z = 1 := by simp [mp, md]

lemma mp_add (a : ℝ) (z z' : ℂ) : mp a z * mp a z' = mp a (z + z') := by
  unfold mp; rw [← Complex.exp_add]; ring_nf

lemma modulusPow_prod_units {k : ℕ} (t : Fin k → ℝˣ) (s : ℂ) : mp (∏ a, (t a).val) s = ∏ a, mp (t a).val s :=
  GeneralLinearForms.Proofs₂.CellParametrisation.mp_prod s (mp_one s) (fun u v hu hv => mp_mul u v hu hv s) Finset.univ t

lemma prod_character_block_split (L₁ L₂ : List CharacterEntry) (h1 : L₁.length = i) (t : Fin (i + l) → ℝˣ) :
    (∏ k : Fin (i + l), ch ((L₁ ++ L₂).getD k 0) (t k) * mp (t k).val ((((i + l : ℕ) : ℂ) - 1) / 2 - k.val)) =
    (∏ a : Fin i, ch (L₁.getD a 0) (t (Fin.castAdd l a)) * mp (t (Fin.castAdd l a)).val (((i : ℂ) - 1) / 2 - a.val)) *
    (∏ b : Fin l, ch (L₂.getD b 0) (t (Fin.natAdd i b)) * mp (t (Fin.natAdd i b)).val (((l : ℂ) - 1) / 2 - b.val)) *
    mp (∏ a : Fin i, (t (Fin.castAdd l a)).val) ((l : ℂ) / 2) * mp (∏ b : Fin l, (t (Fin.natAdd i b)).val) (-(i : ℂ) / 2) := by
  rw [Fin.prod_univ_add, modulusPow_prod_units (fun a => t (Fin.castAdd l a)), modulusPow_prod_units (fun b => t (Fin.natAdd i b))]
  have hA : (∏ a : Fin i, ch ((L₁ ++ L₂).getD (Fin.castAdd l a) 0) (t (Fin.castAdd l a)) * mp (t (Fin.castAdd l a)).val ((((i + l : ℕ) : ℂ) - 1) / 2 - (Fin.castAdd l a).val)) =
      (∏ a : Fin i, ch (L₁.getD a 0) (t (Fin.castAdd l a)) * mp (t (Fin.castAdd l a)).val (((i : ℂ) - 1) / 2 - a.val)) * ∏ a : Fin i, mp (t (Fin.castAdd l a)).val ((l : ℂ) / 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [mul_assoc, mp_add]
    have e : (L₁ ++ L₂).getD (Fin.castAdd l a : Fin (i + l)).val 0 = L₁.getD a.val 0 := by
      rw [Fin.val_castAdd, List.getD_append _ _ _ _ (by rw [h1]; exact a.isLt)]
    rw [e]
    congr 2
    rw [Fin.val_castAdd]; push_cast; ring
  have hB : (∏ b : Fin l, ch ((L₁ ++ L₂).getD (Fin.natAdd i b) 0) (t (Fin.natAdd i b)) * mp (t (Fin.natAdd i b)).val ((((i + l : ℕ) : ℂ) - 1) / 2 - (Fin.natAdd i b).val)) =
      (∏ b : Fin l, ch (L₂.getD b 0) (t (Fin.natAdd i b)) * mp (t (Fin.natAdd i b)).val (((l : ℂ) - 1) / 2 - b.val)) * ∏ b : Fin l, mp (t (Fin.natAdd i b)).val (-(i : ℂ) / 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [mul_assoc, mp_add]
    have e : (L₁ ++ L₂).getD (Fin.natAdd i b : Fin (i + l)).val 0 = L₂.getD b.val 0 := by
      rw [Fin.val_natAdd, List.getD_append_right _ _ _ _ (by rw [h1]; omega), h1, Nat.add_sub_cancel_left]
    rw [e]
    congr 2
    rw [Fin.val_natAdd]; push_cast; ring
  rw [hA, hB]; ring

lemma det_unipotent_mul_torusDiag {k : ℕ} (y : GL (Fin k) ℝ) (hy : Uni y) (t : Fin k → ℝˣ) : (y * dg t).val.det = ∏ a, (t a).val := by
  rw [Units.val_mul, det_mul, GeneralLinearForms.Proofs₂.CellParametrisation.det_uni y hy, GeneralLinearForms.Proofs₂.CellParametrisation.det_diagonalUnits, one_mul]

lemma lift {k : ℕ} (X : Matrix (Fin k) (Fin k) ℝ) (h : X.det ≠ 0) : ∃ m : GL (Fin k) ℝ, m.val = X :=
  ⟨((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)).unit, rfl⟩

end GeneralLinearForms.Proofs₂.OpenCellBlockCoordinates
