import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.FoxKernel.CrossedHomomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.EvaluationRules
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.WeightOneKernel


namespace AbsoluteGrothendieck.TransportRankOne.Cof
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology MvPowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem crossedHom_eq_zero_of_foxDerivative_eq_zero_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {n : ℕ} (ξ : Fin M.h → ℂ_[p]) (hξ : ∀ i, ξ i ^ p ^ n = 1)
    (c : X.F → ℂ_[p]) (hc : Continuous fun v : M.V => c v)
    (hx : ∀ v ∈ M.V, ∀ w ∈ M.V, c (v * w) = c v + AbsoluteGrothendieck.DeterminantFactorization.ev p ξ (th p (M.ab v)) * c w)
    (y : X.F) (hy : y ∈ M.V) (hD : M.D y = 0) : c y = 0 := by
  classical
  obtain ⟨hVo, hb, act, c0, up, U, hP, hF, -⟩ := M.ex
  obtain ⟨⟨E, hE, -, -⟩, -, -, -, -, hcont⟩ := (AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.groupRingEvaluationRules_holds_atEveryPrime (p := p) M.h).2.2 n ξ hξ
  let δ : X.F → ℂ_[p] := fun v => c v - ∑ r, E (M.D v r) * c (M.b r)
  have hδ : ∀ v ∈ M.V, ∀ w ∈ M.V, δ (v * w) = δ v + E (th p (M.ab v)) * δ w := by
    intro v hv w hw
    have hDr : ∀ r, E (M.D (v * w) r) = E (M.D v r) + E (th p (M.ab v)) * E (M.D w r) := fun r => by
      rw [hF.1 v hv w hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
    simp only [δ, hDr, hx v hv w hw, ← hE, add_mul, Finset.sum_add_distrib, mul_sub, Finset.mul_sum, mul_assoc]
    ring
  have h1 : δ 1 = 0 := by
    have h := hδ 1 M.V.one_mem 1 M.V.one_mem
    have h0 : M.ab 1 = 0 := funext fun i => ab_one_apply_atEveryPrime M i
    rw [one_mul, h0, binomialMonomial_zero, map_one, one_mul] at h
    exact left_eq_add.mp h
  let K : Subgroup M.V :=
    { carrier := {v | δ v = 0}
      one_mem' := h1
      mul_mem' := fun {v w} hv hw => by
        have hv' : δ v = 0 := hv
        have hw' : δ w = 0 := hw
        show δ ((v : X.F) * w) = 0
        rw [hδ v v.2 w w.2, hv', hw', mul_zero, add_zero]
      inv_mem' := fun {v} hv => by
        have hv' : δ v = 0 := hv
        have h := hδ _ (M.V.inv_mem v.2) v v.2
        rw [inv_mul_cancel, h1, hv', mul_zero, add_zero] at h
        exact h.symm }
  have hδc : Continuous fun v : M.V => δ v := by
    refine hc.sub (continuous_finsetSum _ fun r _ => Continuous.mul ?_ continuous_const)
    simp only [hE]
    exact hcont M.V Set.univ (fun v => M.D v r)
      (fun I => (continuous_coeff_of_locallyConstant_mod_pow (fun v : M.V => M.D v r) (fun k => hF.2.2.2.1 k r) I).continuousOn)
      |> continuousOn_univ.1
  have hK : IsClosed (K : Set M.V) := isClosed_eq hδc continuous_const
  have hbK : ∀ r, M.b r ∈ K := fun r => by
    show c (M.b r) - ∑ r', E (M.D (M.b r) r') * c (M.b r') = 0
    rw [hF.2.1 r, fin_castAdd_zero_eq, Finset.sum_eq_single r
      (fun r' _ h => by rw [Pi.single_eq_of_ne h, map_zero, zero_mul]) (by simp)]
    simp
  have hyK : δ y = 0 := AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix.mem_of_isClosed_of_isFreeProPBasis p X.hyp.1.2.2.1 hVo hb K hK hbK ⟨y, hy⟩
  simpa [δ, hD] using hyK

end AbsoluteGrothendieck.TransportRankOne.Cof
