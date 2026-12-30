import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedExponentRemoval
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InductiveStep.LowerBlockEmbedding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTypeRestriction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem sup_one {R : Type} [CommRing R] (n p : ℕ) : sup p (1 : GL (Fin n) R) = 0 := by
  unfold sup
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · rw [Units.val_one, Matrix.one_apply_ne]
    intro e; subst e; omega
  · rfl

theorem main : AdelicAnalysis.St_bas → ReductionTheory.St_mat → NextStageTransformationLaws := by
  intro _ _ k _ _ v ϖ t n i l h L x F' hT
  constructor
  · intro r g
    obtain ⟨hu, hs⟩ := GeneralLinearForms.Proofs₂.GammaInductiveStep.lo_uni h r
    have h1 := hT.ty 1 g (fun a b _ => by simp [Matrix.one_apply])
    rw [sup_one, one_mul] at h1
    rw [hT.ty _ g hu, hs, ← h1]
  · intro τ g
    have hL : L.length = i := by have := hT.len; simpa using this
    have hi : i < n := by omega
    unfold ai
    rw [hT.tor _ g (fun j hj => by rw [if_neg (by omega)])]
    congr 1
    rw [Finset.prod_eq_single (⟨i, hi⟩ : Fin n)]
    · simp only [if_true]
      congr 1
      unfold chL chX chU
      have e1 : (L ++ [x]).getD i (1, 1) = x := by
        rw [List.getD_append_right _ _ _ _ (by omega), hL]; simp
      have e2 : ((L ++ [x]).map Prod.snd).getD i 1 = x.2 := by
        rw [List.map_append, List.getD_append_right _ _ _ _ (by simp [hL])]; simp [hL]
      beta_reduce
      rw [e1, e2]; simp
    · intro j _ hj
      have hj' : j.val ≠ i := fun e => hj (Fin.ext e)
      rw [if_neg hj']
      unfold chL chX chU
      simp
    · intro h'; exact absurd (Finset.mem_univ _) h'

end GeneralLinearForms.Proofs₂.WhittakerTypeRestriction
