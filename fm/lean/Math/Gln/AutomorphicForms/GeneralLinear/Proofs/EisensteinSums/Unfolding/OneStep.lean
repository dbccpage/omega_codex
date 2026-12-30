import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Unfolding.ProductAverage

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnfoldingOneStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.UnipotentColumn (last_eq_dite)
open GeneralLinearForms.Proofs₂.FourierCoefficientOneStep (cont_col continuous_lastEntry)
open GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ (AdditiveCharacterProperties₂ ps_of avg_smul)
open GeneralLinearForms.Proofs₂.UnfoldingProductAverage (avg_const)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

def ColumnUnfoldingIntegrand {i l : ℕ} (c : k) (j : ℕ) (F : G k (i + l) → ℂ) (h : G k (i + l)) (x : Fin j → Ad k) : ℂ := F (RankinSelbergDefinitions.col (l + j) (eL l x) * h) * conj (psi (algebraMap k _ c * lastEntry x))

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → UnipotentColumnIdentities → FourierStepOnRadicalType := by
  intro _ _ hp ha hm hu k _ _ _ i l c F j cF hE hj h0 h
  have hψ := ps_of hp k
  have hpn : l + j < i + l := by omega
  have e : (fun y : Fin (l + j) → Ad k => F (RankinSelbergDefinitions.col (l + j) y * h) * conj (psi (algebraMap k _ c * lastEntry y))) = fun y => ColumnUnfoldingIntegrand c j F h fun t => y (Fin.natAdd l t) := by
    funext y
    have U := hu (Ad k) i l (l + j) hpn.le 0 y (Nat.le_add_right l j)
    have e1 : lo l y = eL l fun t => y (Fin.natAdd l t) := by
      funext r
      unfold lo eL
      split_ifs with h1
      · congr 1; apply Fin.ext; simp; omega
      · rfl
    unfold ColumnUnfoldingIntegrand
    rw [U.2.1, mul_assoc, hE, U.2.2.2.1, e1]
    by_cases hj0 : j = 0
    · subst hj0
      have e2 : lastEntry (fun t : Fin 0 => y (Fin.natAdd l t)) = 0 := by rw [last_eq_dite]; simp
      rw [if_pos ⟨rfl, hpn⟩, e2, mul_zero, hψ.zero, map_one, mul_one]
      have := hψ.conj (algebraMap k _ c * lastEntry y)
      linear_combination (F (RankinSelbergDefinitions.col (l + 0) (eL l fun t => y (Fin.natAdd l t)) * h)) * this
    · have e2 : lastEntry (fun t : Fin j => y (Fin.natAdd l t)) = lastEntry y := by
        rw [last_eq_dite, last_eq_dite, dif_pos (Nat.pos_of_ne_zero hj0), dif_pos h0]
        congr 1; apply Fin.ext; simp; omega
      rw [if_neg (fun e => hj0 (by omega)), mul_zero, hψ.zero, one_mul, e2]
  have cG : Continuous fun y : Fin (l + j) → Ad k => ColumnUnfoldingIntegrand c j F h fun t => y (Fin.natAdd l t) := by
    rw [← e]
    exact (cF.comp ((cont_col (l + j)).mul continuous_const)).mul (continuous_conj.comp (hψ.cont.comp (continuous_const.mul (continuous_lastEntry _))))
  have this : ∀ (u : Fin l → Ad k) (x : Fin j → Ad k), (fun t => (Sum.elim u x ∘ finSumFinEquiv.symm) (Fin.natAdd l t)) = x := by
    intro u x; funext t; simp
  calc step c (l + j) F h = avg (fun y : Fin (l + j) → Ad k => F (RankinSelbergDefinitions.col (l + j) y * h) * conj (psi (algebraMap k _ c * lastEntry y))) := rfl
    _ = avg (fun y : Fin (l + j) → Ad k => ColumnUnfoldingIntegrand c j F h fun t => y (Fin.natAdd l t)) := by rw [e]
    _ = avg fun u : Fin l → Ad k => avg fun x : Fin j → Ad k => ColumnUnfoldingIntegrand c j F h fun t => (Sum.elim u x ∘ finSumFinEquiv.symm) (Fin.natAdd l t) :=
      (ha k (Fin (l + j))).sum (Fin l) (Fin j) finSumFinEquiv.symm _ cG
    _ = avg fun _ : Fin l → Ad k => avg (ColumnUnfoldingIntegrand c j F h) := by simp only [this]
    _ = avg (ColumnUnfoldingIntegrand c j F h) := avg_const ha _ _

end GeneralLinearForms.Proofs₂.UnfoldingOneStep
