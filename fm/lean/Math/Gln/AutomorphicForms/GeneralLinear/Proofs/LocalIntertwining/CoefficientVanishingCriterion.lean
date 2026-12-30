import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.DeterminantUnit

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical Matrix.Norms.Operator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion

namespace GeneralLinearForms.Proofs₂.VanishingCriterionNormDet

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem Lc_zero (hc : St_cmp) (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) {f : GL (Fin m) (u.adicCompletion k) → ℂ} (j : ℤ)
    (h : ∀ l : Fin m → ℤ, ∑ i, l i = j → ∀ κ ∈ KO u m, f (dg (fun i => ϖ ^ l i) * κ) = 0) : Lc u ϖ f j = 0 := by
  unfold GammaMultiplicativity.Lc
  rw [finsum_congr fun l => by rw [compactMean_eq_zero hc u fun κ hκ => h l.1 l.2 κ hκ, mul_zero]]
  exact finsum_zero

theorem nrm_det (hb : St_bas) (hm : St_mat) (u : Pl k) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) (l : Fin m → ℤ) {κ : GL (Fin m) (u.adicCompletion k)} (hκ : κ ∈ KO u m) :
    ‖(dg (fun i => ϖ ^ l i) * κ).val.det‖ = (q u : ℝ) ^ (-∑ i, l i) := by
  have h1 := norm_det_eq_one_of_mem_maximalCompact₆ hb u hκ
  have h2 := (hm (u.adicCompletion k) m).dg.2.1 fun i => ϖ ^ l i
  rw [Units.val_mul, Matrix.det_mul, norm_mul]
  have e1 : κ.val.det = (GeneralLinearGroup.det κ).val := rfl
  have e2 : (dg fun i => ϖ ^ l i).val.det = (GeneralLinearGroup.det (dg fun i => ϖ ^ l i)).val := rfl
  have h3 : ∀ s : Finset (Fin m), ∏ i ∈ s, ϖ ^ l i = ϖ ^ ∑ i ∈ s, l i := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, _root_.zpow_add]
  rw [e1, h1, mul_one, e2, h2, h3, Units.val_zpow_eq_zpow_val, norm_zpow, nrm_unif hb u hϖ, _root_.inv_zpow']

end GeneralLinearForms.Proofs₂.VanishingCriterionNormDet
