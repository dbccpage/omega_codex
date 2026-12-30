import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.ValuesSubstitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.IdentityTheorem
namespace AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
open AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ AbsoluteGrothendieck.DeterminantFactorization
  MvPowerSeries Matrix Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tors_norm {h n : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ n = 1) :
    ∀ i, ‖ξ i - 1‖ < 1 :=
  norm_lt_one_of_isTorsionPointOfLevel (n := n) (z := fun i => ξ i - 1) fun i => by simp [hξ i]

theorem groupRingEvaluationRules_holds : GroupRingEvaluationRules p := by
  intro h
  refine ⟨ev_one_eq_constantCoeff, fun _ f hf => ?_, fun n ξ hξ => ?_⟩
  · refine torsionIdentityTheorem_holds (p := p) h f fun n z hz => ?_
    have ht : Tor p (fun i => 1 + z i) := ⟨n, hz⟩
    have := hf _ ht
    rw [ev_eq_taylor_zero] at this
    simpa using this
  · have hz := tors_norm hξ
    set E := polydiscEvalRingHom (fun i => ξ i - 1) hz with hEdef
    have hE : ∀ f, E f = ev p ξ f := fun f => by rw [hEdef, polydiscEvalRingHom_apply, ev_eq_taylor_zero]
    have hzt : isTorsionPointOfLevel p n (fun i => ξ i - 1) := fun i => by simp [hξ i]
    refine ⟨⟨E, hE, fun r => by rw [hEdef, polydiscEvalRingHom_apply, eval_C_eq_rankOneBaseCp_iota],
      fun i => by rw [hEdef, polydiscEvalRingHom_apply, taylor_X_zero _ hz]⟩, fun z => ?_, fun j y f => ?_,
      fun f => ?_, fun σ f => smul_ev_eq_ev_smul σ ξ f, fun T _ S f hf => ?_⟩
    · rw [ev_eq_taylor_zero, ← torsionPointEvalRingHom_apply hzt, grp, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [torsionEvalRingHom_binomialPower hzt]
      simp
    · rw [ev_eq_taylor_zero, taylor_push_zero y _ hz, ev_eq_taylor_zero]
      congr 1
      funext i
      rw [← polydiscEvalRingHom_apply _ hz, map_sub, map_one, polydiscEvalRingHom_apply, ← ev_eq_taylor_zero]
    · have e : ev p ξ f - padicIntToComplexPadic p (constantCoeff f) = E (f - C (constantCoeff f)) := by
        rw [map_sub, hE, hEdef, polydiscEvalRingHom_apply _ hz (C _), eval_C_eq_rankOneBaseCp_iota]
      rw [e, hEdef, polydiscEvalRingHom_apply]
      exact tay_lt_one _ hz _ (by simp)
    · simp only [ev_eq_taylor_zero]
      exact tay_contOn S _ hz f hf

end
end AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
