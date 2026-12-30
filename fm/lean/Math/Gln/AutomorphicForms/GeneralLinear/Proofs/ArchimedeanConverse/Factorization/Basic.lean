import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.MirabolicTranslates.BlockMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseFactorizationBasic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.IwahoriBlockMatrices (mk mk_mul mk_one ext2 col_val eta mk_cc mk_cl mk_lc blockMatrix_last_last)
open GeneralLinearForms.Proofs₂.MirabolicBlockMatrices (row_val)

theorem main : St_fac := by
  intro R _ m γ r' b
  intro r'' h a c ha hc
  have ha' : a = Fin.last m := Fin.ext (by have := a.2; simp only [Fin.val_last]; omega)
  subst ha'
  rw [Units.val_mul, Units.val_mul, Units.val_mul, row_val, row_val, col_val, eta γ.val, mk_mul, mk_mul, mk_mul]
  have hr : (fun b => γ.val (Fin.last m) b.castSucc) ᵥ* (1 : Matrix (Fin m) (Fin m) R) + γ.val (Fin.last m) (Fin.last m) • r' = r'' := by
    funext j; simp [r'']
  refine Fin.lastCases ?_ (fun c' => ?_) c
  · simp only [blockMatrix_last_last, if_true]
    simp only [hr, dotProduct_zero, zero_add, mul_one, add_zero, zero_dotProduct] at *
    rw [add_comm]; simpa [add_comm] using h
  · have hne : Fin.last m ≠ c'.castSucc := (Fin.castSucc_lt_last c').ne'
    simp only [mk_lc, hne, if_false]
    simp only [hr, dotProduct_zero, zero_add, mul_one, add_zero, Pi.add_apply, Pi.smul_apply, vecMul_one, smul_eq_mul, Pi.neg_apply]
    have h' : r'' ⬝ᵥ b + γ.val (Fin.last m) (Fin.last m) = 1 := by rw [add_comm]; exact h
    have hdot : r'' ⬝ᵥ b = (fun b => γ.val (Fin.last m) b.castSucc) ⬝ᵥ b + γ.val (Fin.last m) (Fin.last m) * (r' ⬝ᵥ b) := by
      simp [r'', dotProduct, Finset.sum_add_distrib, Finset.mul_sum, add_mul, mul_assoc]
    rw [hdot] at h'
    have e : r'' c' = γ.val (Fin.last m) c'.castSucc + γ.val (Fin.last m) (Fin.last m) * r' c' := rfl
    simp
    rw [e]
    linear_combination (-(γ.val (Fin.last m) c'.castSucc + γ.val (Fin.last m) (Fin.last m) * r' c')) * h'

end GeneralLinearForms.Proofs₂.ConverseFactorizationBasic
