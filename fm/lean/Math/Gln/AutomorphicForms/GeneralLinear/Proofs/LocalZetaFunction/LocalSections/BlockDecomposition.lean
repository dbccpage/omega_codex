import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedModel.CellDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.BlockMatrixRules

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalSectionInduced
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (mu um_mu_cancel blockDiag_one₃ blockDiag_mul₄)
open GeneralLinearForms.Proofs₂.BigCellSupportInduction (f0 fL)

variable {R : Type} [CommRing R] {i : ℕ}

theorem diagonal_eq_blockDiagonal₂ (s : Fin (i + 1) → Rˣ) : dg s = bl (dg fun j : Fin i => s j.castSucc) (dg fun _ : Fin 1 => s (Fin.last i)) := by
  apply Units.ext
  show diagonal _ = reindex finSumFinEquiv finSumFinEquiv (fromBlocks (diagonal fun a : Fin i => (s a.castSucc : R)) 0 0 (diagonal fun _ : Fin 1 => (s (Fin.last i) : R)))
  ext r c
  obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
  obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective c
  rcases r with r | r <;> rcases c with c | c
  · rw [f0, f0]; simp [diagonal_apply]
  · have := Fin.fin_one_eq_zero c; subst this
    rw [f0, fL]; simp [(Fin.castSucc_lt_last r).ne]
  · have := Fin.fin_one_eq_zero r; subst this
    rw [f0, fL]; simp [(Fin.castSucc_lt_last c).ne']
  · have := Fin.fin_one_eq_zero c; subst this
    have := Fin.fin_one_eq_zero r; subst this
    rw [fL]; simp

theorem uni_dec (y : GL (Fin (i + 1)) R) (hy : Uni y) : ∃ (u : Blk (i + 1) i → R) (y₁ : GL (Fin i) R), Uni y₁ ∧ y = uni u * bl y₁ 1 := by
  set M : Matrix (Fin i) (Fin i) R := y.val.submatrix Fin.castSucc Fin.castSucc with hM
  have hMe : ∀ a b : Fin i, b ≤ a → M a b = if a = b then 1 else 0 := fun a b h => by
    rw [hM, submatrix_apply, hy _ _ (Fin.castSucc_le_castSucc_iff.2 h)]; simp
  have hd : M.det = 1 := by
    rw [det_of_isUpperTriangular (fun a b (h : b < a) => by rw [hMe a b h.le, if_neg h.ne'])]
    exact Finset.prod_eq_one fun a _ => by rw [hMe a a le_rfl, if_pos rfl]
  refine ⟨mu (of fun r (_ : Fin 1) => y.val r.castSucc (Fin.last i)), M.nonsingInvUnit (by rw [hd]; exact isUnit_one), hMe, ?_⟩
  apply Units.ext
  rw [Units.val_mul, unipotent_val_eq_reindex_fromBlocks, um_mu_cancel]
  show _ = _ * reindex finSumFinEquiv finSumFinEquiv (fromBlocks M 0 0 (1 : GL (Fin 1) R).val)
  simp only [reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  ext r c
  obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
  obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective c
  rcases r with r | r <;> rcases c with c | c
  · rw [f0, f0]; simp [hM]
  · have := Fin.fin_one_eq_zero c; subst this
    rw [f0, fL]; simp
  · have := Fin.fin_one_eq_zero r; subst this
    rw [fL, f0, hy _ _ (Fin.castSucc_lt_last c).le]; simp [(Fin.castSucc_lt_last c).ne']
  · have := Fin.fin_one_eq_zero c; subst this
    have := Fin.fin_one_eq_zero r; subst this
    rw [fL, hy _ _ le_rfl]; simp

theorem unipotent_mul_diagonal_block_decomposition (y : GL (Fin (i + 1)) R) (hy : Uni y) (s : Fin (i + 1) → Rˣ) : ∃ (u : Blk (i + 1) i → R) (y₁ : GL (Fin i) R), Uni y₁ ∧
    y * dg s = uni u * bl (y₁ * dg fun j : Fin i => s j.castSucc) (dg fun _ : Fin 1 => s (Fin.last i)) := by
  obtain ⟨u, y₁, h1, e⟩ := uni_dec y hy
  refine ⟨u, y₁, h1, ?_⟩
  rw [e, diagonal_eq_blockDiagonal₂, mul_assoc, ← blockDiag_mul₄, one_mul]

theorem det_diagonal_val {n : ℕ} (s : Fin n → Rˣ) : (dg s).val.det = ∏ j, (s j : R) := by
  show (diagonal _).det = _
  rw [det_diagonal]

end GeneralLinearForms.Proofs₂.LocalSectionInduced
