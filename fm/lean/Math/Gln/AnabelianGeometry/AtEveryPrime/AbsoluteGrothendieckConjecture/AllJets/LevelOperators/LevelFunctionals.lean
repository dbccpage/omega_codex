import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.LevelOperators.LevelFunctionals
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main

namespace AbsoluteGrothendieck.DepthThreeToAllJets.LevelOperators
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity AbsoluteGrothendieck.DepthThreeToAllJets.ConjugationDerivative
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon CtxAtEveryPrime WeightHomsKillingCusps)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M st_M_le)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F} {k : ℕ} {D : Set (ℕ × ℕ)}
set_option linter.unusedSectionVars false

theorem monomial_restrict_mem_monomials_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hV : IsOpenNormalOverN V) {N : Subgroup F} (hN : N ≤ V) {d : ℕ × ℕ} {h : V → ℂ_[p]}
    (hh : h ∈ Mon p ρ V d) : (fun v : N => h ⟨v, hN v.2⟩) ∈ Mon p ρ N d :=
  (FirstOrderJetsCompleteCurves.U.bidegreeSpanBasicFacts_holds_atEveryPrime p H0 F ρ hC V hV.1 hV.2.1).2.2.2.2.2.1 N hN d h hh

theorem monomialSpan_restrict_mem_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hV : IsOpenNormalOverN V) {N : Subgroup F} (hN : N ≤ V) {h : V → ℂ_[p]}
    (hh : h ∈ BidegreeSpan p ρ V D) : (fun v : N => h ⟨v, hN v.2⟩) ∈ BidegreeSpan p ρ N D := by
  induction hh using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, hm⟩ := hm
    exact Submodule.subset_span ⟨d, hd, monomial_restrict_mem_monomials_atEveryPrime hC hV hN hm⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ a hx

theorem mem_quotientBidegreeFunctionals_of_mem_level_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hV : IsOpenNormalOverN V) {f : F → ℂ_[p]} (hf : f ∈ Lev p ρ V k D) :
    f ∈ QuotientBidegreeFunctionals p ρ (st_M p V k) D := by
  refine ⟨⟨hf.1, hf.2.1, fun y => ?_⟩, hf.2.2.1⟩
  obtain ⟨h, hh, e⟩ := hf.2.2.2 y
  convert monomialSpan_restrict_mem_atEveryPrime hC hV (st_M_le p V k) hh using 1
  exact funext fun v => e ⟨v, st_M_le p V k v.2⟩ v.2

end

end AbsoluteGrothendieck.DepthThreeToAllJets.LevelOperators
