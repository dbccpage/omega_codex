import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Curl.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.Curl.WeightZeroDirections
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets.Curl₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon CtxAtEveryPrime WeightHomsKillingCusps)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan cj)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "ab" => Abelianization.of

theorem relatorKillerIsCurl_holds₂_atEveryPrime (p : ℕ) [Fact p.Prime] : RelatorKillerIsCurlAtEveryPrime p := by
  intro B c V hO g α β hG h2 j b f hf
  have hC := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c
  obtain ⟨X, hX, hI⟩ := exists_weightZero_directions_integrable_atEveryPrime hC hO hG j
  obtain ⟨hV, hVo, hN⟩ := hO
  choose m hm hm' using fun r => exists_descend_abelianBidegreePolynomials (hf.1.2.2 (gn α β r))
  have lo : IsLowerSet (TotalAndWeightOneDegreeBelow (j + 1) b) := fun a b h ha =>
    ⟨lt_of_le_of_lt (add_le_add h.1 h.2) ha.1, lt_of_le_of_lt h.2 ha.2⟩
  obtain ⟨φ, h1, h3⟩ := exists_antisymm_of_divergence_eq_zero (translationAction ℂ_[p] (Abelianization V)).toRingHom (groupAlgebraRelatorCoordinate p α β) (abelianBidegreePolynomials c.ρ V (TotalAndWeightOneDegreeBelow j b))
    (abelianBidegreePolynomials c.ρ V (TotalAndWeightOneDegreeBelow (j + 1) b)) (translationAction_mem_abelianBidegreePolynomials_atEveryPrime hC hV hVo lo) (by
      rintro ⟨i, _ | _⟩ n hn
      · show translationAction _ _ (-_) n ∈ _
        rw [map_neg]
        exact neg_mem (translationAction_sub_one_lowers_degree_atEveryPrime hC hV hVo j b _ n hn)
      · exact translationAction_sub_one_lowers_degree_atEveryPrime hC hV hVo j b _ n hn)
    (R_span α β (hX ⟨0, by omega⟩)) (R_span α β (hX ⟨1, by omega⟩))
    (fun n hn => by
      obtain ⟨n', a1, a2, -⟩ := hI ⟨0, by omega⟩ j b le_rfl n hn
      exact ⟨n', a1, a2⟩)
    (fun n hn h0 => by
      obtain ⟨n', a1, a2, a3⟩ := hI ⟨1, by omega⟩ j b le_rfl n hn
      exact ⟨n', a1, a3 _ (by simp) h0, a2⟩) m hm (funext_abelianization fun w => by
      rw [Finset.sum_apply]
      refine (Finset.sum_congr rfl fun r _ =>
        translationAction_groupAlgebraRelatorCoordinate α β r (M := fun y => f (y * gn α β r) - f y) (hm' r) w).trans ?_
      rw [← fox_eq_sum_rho_of_kernel_invariant α β _ (fun r z hz y _ => by
          rw [mul_assoc, map_mul_of_mem_abelianisationKernel p c.ρ hf.1 hz, map_mul_of_mem_abelianisationKernel p c.ρ hf.1 hz]; ring) w.2,
        GeneratorDifferences.fox_eq_sub_of_generator_differences α β _ f (fun r w => by ring), hf.2 _ _ hG.rl, sub_self]
      rfl)
  refine ⟨fun r s => extendByZeroLinear p V fun v => φ r s (ab v), fun r s => ⟨?_, ?_⟩, fun r w hw => ?_⟩
  · have e : (fun v : V => extendByZeroLinear p V (fun v => φ r s (ab v)) v) = fun v => φ r s (ab v) := 
      funext fun v => xt_one_apply_coe (fun v => φ r s (ab v)) v
    rw [e]
    exact (h1 r s).1
  · beta_reduce
    rw [← map_neg, (h1 r s).2]; rfl
  · refine (hm' r ⟨w, hw⟩).symm.trans ?_
    rw [h3 r, Finset.sum_apply]
    exact Finset.sum_congr rfl fun s _ => translationAction_groupAlgebraRelatorCoordinate α β s (fun v => (xt_one_apply_coe (fun v => φ r s (ab v)) v).symm) ⟨w, hw⟩

end

end AbsoluteGrothendieck.DepthThreeToAllJets.Curl₂
