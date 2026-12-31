import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.UnipotentMeasure.ConjugationScaling

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentMeasureConjugation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant (logNorm_one₄ logNorm_prod logNormDet_diagonal_eq_sum)

theorem main : AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_avg → St_mat → ReductionTheoryDef3 → St_lin → St_cont → ColumnStepConjugationModuli := by
  intro hl ha hm _ hlin hcont k _ _ _ n l ν B hln Z
  haveI := Z.sf
  haveI := (ha k (Fin l)).haar
  haveI : SFinite (muP k (Fin l)) := inferInstance
  have hc := (hcont k n l).1
  refine ⟨fun h a => ?_, fun t => ?_⟩
  · have hμ := hlin k l (transposeInverse₃ a)
    have hν := Z.cjU hln (up (Nat.le_succ l) a)
    rw [((hm (Ad k) n).reductionTheoryField1.2 l (l + 1) (Nat.le_succ l) hln).1 a] at hν
    have e : lnd (up (Nat.le_succ l) a : G k (l + 1)) = lnd a := by
      unfold lnd; rw [((hm (Ad k) (l + 1)).up l _ a).1]
    rw [stepMeasure_map_conj hc ν (up h a) _ (conj_col_up (hm _ n) h a) _ _ hμ hν, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      logNormDet_invTranspose (hl k), e]
    congr 3
    push_cast; ring
  · have hμ := hlin k l (dg fun a : Fin l => (t (Fin.castLE hln.le a))⁻¹ * t ⟨l, hln⟩)
    have hν := Z.cjT t
    rw [stepMeasure_map_conj hc ν (dg t) _ (conj_col_diagonal hln t) _ _ hμ hν, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      sum_split hln (fun i => ln (t i))]
    congr 4
    rw [logNormDet_diagonal_eq_sum (hl k) (hm _ l), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(hl k).mul, ideleLogNorm_inv₃ (hl k)]; ring

end GeneralLinearForms.Proofs₂.UnipotentMeasureConjugation
