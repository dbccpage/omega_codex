import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Gluing.RowsAndColumns
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Approximation.FinitePlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ApproximationRowNorms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.IwahoriBlockMatrices (mk mk_mul mk_one ext2 col_val eta mk_cc mk_cl mk_lc blockMatrix_last_last low)
open GeneralLinearForms.Proofs₂.MirabolicBlockMatrices (lastRow_eq₂)
open GeneralLinearForms.Proofs₂.GluingRowFunction (norm_vecMul_eq_of_mem_integralGL)
open GeneralLinearForms.Proofs₂.MirabolicFourierCoefficients (norm_sum_le_of_forall_norm_le₅)
open GeneralLinearForms.Proofs₂.ApproximationAtFinitePlaces (um near_one)
open GeneralLinearForms.Proofs₂.GluingReduction (ex_min)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem norm_add_le_max_adicCompletion_vec (hb : AdeleComponentProperties k) (u : Pl k) (a b : Fin n → u.adicCompletion k) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ :=
  (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun i =>
    (um hb u (a i) (b i)).trans (max_le_max (norm_le_pi_norm a i) (norm_le_pi_norm b i))

theorem iso (hb : AdeleComponentProperties k) (u : Pl k) (a b : Fin n → u.adicCompletion k) (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  refine le_antisymm ((norm_add_le_max_adicCompletion_vec hb u a b).trans (max_le le_rfl h.le)) ?_
  by_contra hc
  have h1 : ‖a + b‖ < ‖a‖ := not_le.1 hc
  have := norm_add_le_max_adicCompletion_vec hb u (a + b) (-b)
  rw [add_neg_cancel_right, norm_neg] at this
  exact absurd this (not_le.2 (max_lt h1 h))

theorem norm_vecMul_le_mul_sum (hb : AdeleComponentProperties k) (u : Pl k) (e : Fin n → u.adicCompletion k) (y : Matrix (Fin n) (Fin n) (u.adicCompletion k)) : ‖e ᵥ* y‖ ≤ ‖e‖ * ∑ i, ∑ j, ‖y i j‖ := by
  have hY : ∀ i j, ‖y i j‖ ≤ ∑ i, ∑ j, ‖y i j‖ := fun i j =>
    (Finset.single_le_sum (f := fun j => ‖y i j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖y i j‖) (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i))
  have h0 : 0 ≤ ∑ i, ∑ j, ‖y i j‖ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) h0)).2 fun j => ?_
  refine norm_sum_le_of_forall_norm_le₅ hb u _ _ _ (mul_nonneg (norm_nonneg _) h0) fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul (norm_le_pi_norm e i) (hY i j) (norm_nonneg _) (norm_nonneg _)

end GeneralLinearForms.Proofs₂.ApproximationRowNorms
