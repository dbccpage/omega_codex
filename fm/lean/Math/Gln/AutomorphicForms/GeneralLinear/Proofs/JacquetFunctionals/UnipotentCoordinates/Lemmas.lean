import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Restriction.OpenCell
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Existence.IntegralFormula

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentCoordinateLemmas
open GeneralLinearForms.Proofs₂.OpenCellRestriction GeneralLinearForms.Proofs₂.ElementaryMatrixCommutation GeneralLinearForms.Proofs₂.JacquetFunctionalIntegralFormula GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : LongestWeylUnipotentFactorisation := by
  intro 𝕜 _ n x y
  obtain ⟨hur, -, -, hs1, hs2, -, -⟩ := firstRowUnipotentEntries_holds 𝕜 n
  set A := up (Nat.le_succ n) (wl n * nN y) with hA
  have r1 : ∀ (a : Fin (n + 1)) (b : Fin n), (A * sg (n + 1)).val a b.succ = A.val a b.castSucc := by
    intro a b
    have := hs1 (A * sg (n + 1)) a b
    rw [mul_inv_cancel_right] at this
    exact this.symm
  have r2 : ∀ a : Fin (n + 1), (A * sg (n + 1)).val a 0 = A.val a (Fin.last n) := by
    intro a
    have := hs2 (A * sg (n + 1)) a
    rw [mul_inv_cancel_right] at this
    exact this.symm
  have mul_ur : ∀ (g : GL (Fin (n + 1)) 𝕜) (a b : Fin (n + 1)), (g * ur x).val a b = g.val a b + g.val a 0 * Fin.cases (motive := fun _ => 𝕜) 0 x b := by
    intro g a b
    rw [Units.val_mul, Matrix.mul_apply]
    simp only [hur, mul_add, Finset.sum_add_distrib]
    simp
  apply Units.ext
  ext i j
  rw [longWeyl_mul_apply₂, nN_val, mul_ur, r2]
  refine Fin.lastCases ?_ (fun a => ?_) i
  · rw [Fin.rev_last, hA, upperBlock_apply_last_last]
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [r2, hA, upperBlock_apply_last_last]; simp
    · rw [r1, hA, up_lc]
      have h1 : ¬ (0 : Fin (n + 1)) = k.succ := (Fin.succ_ne_zero k).symm
      have h2 : (0 : Fin (n + 1)) < k.succ := Fin.succ_pos k
      simp [h1, h2, jn]
  · rw [Fin.rev_castSucc, hA, up_cl]
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [r2, hA, up_cl]
      have h1 : ¬ (Fin.rev a).succ = 0 := Fin.succ_ne_zero _
      have h2 : ¬ (Fin.rev a).succ < 0 := Fin.not_lt_zero _
      simp [h1, h2]
    · rw [r1, hA, up_cc, longWeyl_mul_apply₂, nN_val]
      simp only [zero_mul, add_zero, Fin.succ_inj, Fin.succ_lt_succ_iff]
      by_cases e1 : Fin.rev a = k
      · simp [e1]
      · by_cases e2 : Fin.rev a < k
        · simp [e1, e2, jn]
        · simp [e1, e2]

end GeneralLinearForms.Proofs₂.UnipotentCoordinateLemmas
