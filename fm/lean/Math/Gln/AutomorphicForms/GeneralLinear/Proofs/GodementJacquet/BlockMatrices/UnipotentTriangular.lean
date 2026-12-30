import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockMatrices.UnipotentRadical

open Matrix RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BlockDiagonalMatrices₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {R : Type} [CommRing R] {i l : ℕ}

theorem castAdd_le_castAdd_iff {p q : Fin i} : Fin.castAdd l q ≤ Fin.castAdd l p ↔ q ≤ p := Iff.rfl

theorem natAdd_le_natAdd_iff_le {p q : Fin l} : Fin.natAdd i q ≤ Fin.natAdd i p ↔ q ≤ p := by
  show i + q.val ≤ i + p.val ↔ q.val ≤ p.val; omega

theorem castAdd_le_natAdd (p : Fin l) (q : Fin i) : Fin.castAdd l q ≤ Fin.natAdd i p := by
  show q.val ≤ i + p.val; omega

theorem not_natAdd_le_castAdd (p : Fin i) (q : Fin l) : ¬ Fin.natAdd i q ≤ Fin.castAdd l p := by
  show ¬ i + q.val ≤ p.val; have := p.isLt; omega

theorem reindexBlocks_submatrix (y : Matrix (Fin (i + l)) (Fin (i + l)) R) : rb (y.submatrix finSumFinEquiv finSumFinEquiv) = y := by
  ext a b; simp [rb]

theorem unit_of_uni {k : ℕ} (M : Matrix (Fin k) (Fin k) R) (h : ∀ p q, q ≤ p → M p q = if p = q then 1 else 0) :
    ∃ a : GL (Fin k) R, a.val = M := by
  have hd : M.det = 1 := by
    rw [det_of_upperTriangular (fun p q hqp => by
      have hqp' : q < p := hqp
      rw [h p q hqp'.le, if_neg (ne_of_lt hqp').symm])]
    exact Finset.prod_eq_one fun p _ => by simpa using h p p le_rfl
  exact ⟨((isUnit_iff_isUnit_det M).mpr (by rw [hd]; exact isUnit_one)).unit, rfl⟩

theorem f_uni (y : GL (Fin (i + l)) R) : Uni y ↔ ∃ (x : Blk (i + l) i → R) (a : GL (Fin i) R) (d : GL (Fin l) R),
    Uni a ∧ Uni d ∧ y = RamanujanSelberg.uni x * bl a d := by
  constructor
  · intro hy
    obtain ⟨a, ha⟩ := unit_of_uni (fun p q : Fin i => y.val (Fin.castAdd l p) (Fin.castAdd l q)) (fun p q hqp => by
      rw [hy _ _ (castAdd_le_castAdd_iff.2 hqp)]; simp)
    obtain ⟨d, hd⟩ := unit_of_uni (fun p q : Fin l => y.val (Fin.natAdd i p) (Fin.natAdd i q)) (fun p q hqp => by
      rw [hy _ _ (natAdd_le_natAdd_iff_le.2 hqp)]; simp)
    have h21 : ∀ (p : Fin l) (q : Fin i), y.val (Fin.natAdd i p) (Fin.castAdd l q) = 0 := fun p q => by
      rw [hy _ _ (castAdd_le_natAdd p q)]; simp
    refine ⟨xb (of (fun p q => y.val (Fin.castAdd l p) (Fin.natAdd i q)) * d.inv), a, d, fun p q h => ?_, fun p q h => ?_, ?_⟩
    · simp only [ha]; rw [hy _ _ (castAdd_le_castAdd_iff.2 h)]; simp
    · simp only [hd]; rw [hy _ _ (natAdd_le_natAdd_iff_le.2 h)]; simp
    · apply Units.ext
      rw [Units.val_mul, uni_val, blockDiag_val, ← rb_map_mul, fromBlocks_multiply, Xb_xb_cancel]
      simp only [Matrix.mul_assoc, d.inv_val, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      conv_lhs => rw [← reindexBlocks_submatrix y.val]
      congr 1
      ext (p | p) (q | q) <;> (simp [h21, ha, hd]; try rfl)
  · rintro ⟨x, a, d, ha, hd, rfl⟩ p q hqp
    have hv : (RamanujanSelberg.uni x * bl a d).val = rb (fromBlocks a.val (UnipotentBlockMatrix₂ x * d.val) 0 d.val) := by
      rw [Units.val_mul, uni_val, blockDiag_val, ← rb_map_mul, fromBlocks_multiply]; simp
    rw [hv]
    revert hqp
    refine Fin.addCases (fun p => ?_) (fun p => ?_) p <;> refine Fin.addCases (fun q => ?_) (fun q => ?_) q <;>
      intro hqp <;> simp [rb]
    · exact ha p q (castAdd_le_castAdd_iff.1 hqp)
    · exact absurd hqp (not_natAdd_le_castAdd p q)
    · exact hd p q (natAdd_le_natAdd_iff_le.1 hqp)

end
end GeneralLinearForms.GodementJacquet.BlockDiagonalMatrices₂
