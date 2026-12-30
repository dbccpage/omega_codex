import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FormLeibnizRule.KoszulDerivatives
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.DifferentiableVectors

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.FormLeibnizRule₂
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O
  AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Du AbsoluteGrothendieck.MultivariableSenOperator.J MvPowerSeries Matrix
open AbsoluteGrothendieck.OpenSubgroupModule.Sec (hasCyclotomicDeriv hasCyclotomicDeriv_map hasCyclotomicDeriv_add hasCyclotomicDeriv_smul hasCyclotomicDeriv_sum sc_S sc_S_span_atEveryPrime)
open scoped MvPowerSeries.WithPiTopology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem exists_differentiable_vectors_span_jets_atEveryPrime {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
    (hS : OpenSubgroupModule.SenAtEveryPrime p act N U T) (k : ℕ) : ∃ (n : Fin R → ℕ) (M : (Σ r : Fin R, Fin (n r)) → Fin R → padicComplexPowerSeries p h),
      (∀ l, M l ∈ sc_S act N U T) ∧ spansModIdeal (higherOrderIdeal h k) M := by
  classical
  choose s hs hZ using fun r : Fin R => sc_S_span_atEveryPrime hS k (Pi.single r 1)
  choose n f g hg using fun r => Submodule.mem_span_set'.1 (hs r)
  refine ⟨n, fun l => (g l.1 l.2).1, fun l => (g l.1 l.2).2, fun a => ⟨fun l => a l.1 * C (f l.1 l.2), fun i => ?_⟩⟩
  have e : a i - ∑ l : (Σ r : Fin R, Fin (n r)), a l.1 * C (f l.1 l.2) * (g l.1 l.2).1 i =
      ∑ r, a r * ((Pi.single r 1 : Fin R → padicComplexPowerSeries p h) i - s r i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Fintype.sum_sigma]
    refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
    rw [← hg r, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [Pi.smul_apply, smul_eq_C_mul, mul_assoc]
  rw [e]
  exact Ideal.sum_mem _ fun r _ => Ideal.mul_mem_left _ _ (hZ r i)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.FormLeibnizRule₂
