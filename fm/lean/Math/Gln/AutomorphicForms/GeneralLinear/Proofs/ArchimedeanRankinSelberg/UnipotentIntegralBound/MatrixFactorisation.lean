import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.ZetaIntegrals.DiagonalCoordinates
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.JacquetShalikaTransform.SuperdiagonalLastRow
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.Factorisation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TorusTranslation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.OpenCellRestriction GeneralLinearForms.Proofs₂.ZetaIntegralConvergence₃

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def dl (τ : 𝕜ˣ) : GL (Fin (n + 1)) 𝕜 := dg (Fin.snoc (α := fun _ => 𝕜ˣ) (fun _ : Fin n => 1) τ)

theorem torusDiag_mul_apply {k : ℕ} (u v : Fin k → 𝕜ˣ) : dg u * dg v = dg fun i => u i * v i := by
  apply Units.ext
  show (diagonal fun i => (u i).val) * (diagonal fun i => (v i).val) = diagonal fun i => (u i * v i).val
  rw [diagonal_mul_diagonal]; rfl

theorem torusDiag_const_one {k : ℕ} : dg (fun _ : Fin k => (1 : 𝕜ˣ)) = 1 := by
  apply Units.ext
  show (diagonal fun _ => ((1 : 𝕜ˣ) : 𝕜)) = 1
  simp

theorem diagonal_eq_embedding_mul_last (t : Fin (n + 1) → 𝕜ˣ) : dg t = up (Nat.le_succ n) (dg fun i : Fin n => t i.castSucc) * dl (t (Fin.last n)) := by
  rw [blockEmbedding_diagonal_eq_diagonal_snoc, dl, torusDiag_mul_apply]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem comm (h : GL (Fin n) 𝕜) (τ : 𝕜ˣ) : up (Nat.le_succ n) h * dl τ = dl τ * up (Nat.le_succ n) h := by
  apply Units.ext
  ext i j
  rw [Units.val_mul, Units.val_mul]
  show ((up (Nat.le_succ n) h).val * diagonal fun i => (Fin.snoc (α := fun _ => 𝕜ˣ) (fun _ : Fin n => 1) τ i).val) i j =
    ((diagonal fun i => (Fin.snoc (α := fun _ => 𝕜ˣ) (fun _ : Fin n => 1) τ i).val) * (up (Nat.le_succ n) h).val) i j
  rw [mul_diagonal, diagonal_mul]
  refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
  · rw [mul_comm]
  · rw [up_lc]; simp
  · rw [up_cl]; simp
  · simp

theorem uc_mul_apply (x : Fin n → 𝕜) (η : GL (Fin (n + 1)) 𝕜) (i b : Fin (n + 1)) :
    (uc x * η).val i b = η.val i b + Fin.lastCases (motive := fun _ => 𝕜) 0 x i * η.val (Fin.last n) b := by
  rw [Units.val_mul, Matrix.mul_apply]
  simp only [GeneralLinearForms.Proofs₂.CellUnipotentCoordinates.uc_val_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem split (y : GL (Fin (n + 1)) 𝕜) (hy : Uni y) : ∃ (b : Fin n → 𝕜) (y' : GL (Fin n) 𝕜), Uni y' ∧ y = uc b * up (Nat.le_succ n) y' := by
  refine ⟨fun a => y.val a.castSucc (Fin.last n), nN fun p => y.val p.1.1.castSucc p.1.2.castSucc, GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.nN_uni _, ?_⟩
  apply Units.ext
  ext i j
  rw [uc_mul_apply]
  refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun d => ?_) j
  · rw [upperBlock_apply_last_last, hy _ _ le_rfl]; simp
  · rw [up_lc, hy _ _ (Fin.le_last _), if_neg (Fin.castSucc_lt_last d).ne']; simp
  · rw [up_cl, upperBlock_apply_last_last]; simp
  · rw [up_cc, up_lc, GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.nN_val]
    unfold GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.UpperUnitriangularMatrix₂
    by_cases h1 : a = d
    · subst h1; rw [hy _ _ le_rfl]; simp
    · rw [if_neg h1]
      by_cases h2 : a < d
      · rw [dif_pos h2]; simp
      · rw [dif_neg h2, hy _ _ (by simpa using not_lt.mp h2), if_neg (by simpa using h1)]; simp

theorem move (h : GL (Fin n) 𝕜) (b : Fin n → 𝕜) (y' : GL (Fin n) 𝕜) (t : Fin (n + 1) → 𝕜ˣ) (g : GL (Fin (n + 1)) 𝕜) :
    up (Nat.le_succ n) h * (uc b * up (Nat.le_succ n) y' * dg t * g) =
      uc (h.val.mulVec b) * dg (fun _ => 1) * (up (Nat.le_succ n) (h * (y' * dg (fun i : Fin n => t i.castSucc) * 1)) * (dl (t (Fin.last n)) * g)) := by
  rw [diagonal_eq_embedding_mul_last t, torusDiag_const_one, mul_one, mul_one, map_mul, map_mul]
  simp only [← mul_assoc]
  rw [GeneralLinearForms.Proofs₂.JacquetShalikaTransform.upperBlock_mul_unipotentColumn]

end GeneralLinearForms.Proofs₂.TorusTranslation
