import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Semisimplicity.Descent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan Mon)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}

theorem quotientBidegreeFunctionals_subset_of_le_atEveryPrime {B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) {V V' : Subgroup c.F} (hV : IsOpenNormalOverN V) (h : V' ≤ V)
    (D : Set (ℕ × ℕ)) : QuotientBidegreeFunctionals p c.ρ V D ⊆ QuotientBidegreeFunctionals p c.ρ V' D := by
  rintro f ⟨⟨h1, h2, h3⟩, h4⟩
  refine ⟨⟨h1, h2, fun y => ?_⟩, h4⟩
  have hq := (FirstOrderJetsCompleteCurves.U.bidegreeSpanBasicFacts_holds_atEveryPrime p B.H0 c.F c.ρ (FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c) V hV.1 hV.2.1).2.2.2.2.2.1 V' h
  have key : ∀ m ∈ BidegreeSpan p c.ρ V D, (fun v : V' => m ⟨v, h v.2⟩) ∈ BidegreeSpan p c.ρ V' D := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨d, hd, hm⟩ := hm
      exact Submodule.subset_span ⟨d, hd, hq d m hm⟩
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx => exact Submodule.smul_mem _ a hx
  exact key _ (h3 y)

theorem descentFromSubgroup_of_senOperatorWeightFacts_atEveryPrime (hT : SenOperatorWeightFactsAtEveryPrime p) : DescentStep₂AtEveryPrime p := by
  intro B c T hSt l hl V V' hV hV' hle y j b hy
  have tl := hT B c T hSt V hV
  refine ⟨fun m hm => hy.1 m fun v hv => hm v (hle hv), fun f hf v hv => ?_⟩
  have := hV'.1
  have : Finite (c.F ⧸ V') := Subgroup.quotient_finite_of_isOpen _ hV'.2.1
  obtain ⟨f', hf', rfl⟩ := sum_translate_pow_surjective_on_functionals p tl.toTlA hv V'.index Subgroup.index_ne_zero_of_finite b j f hf
  have h0 := fun z hz => sub_eq_zero.2 (hy.2 f' (quotientBidegreeFunctionals_subset_of_le_atEveryPrime p c hV hle _ hf') z hz)
  rw [← sub_eq_zero, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  have e : ∀ i ∈ Finset.range V'.index, CorrectedNilpotentPart T l (tr (v ^ i) f') v - RightDefectOperator y (tr (v ^ i) f') v =
      (CorrectedNilpotentPart T l f' (v ^ (i + 1)) - RightDefectOperator y f' (v ^ (i + 1))) - (CorrectedNilpotentPart T l f' (v ^ i) - RightDefectOperator y f' (v ^ i)) := by
    intro i _
    rw [np_tr_comm p tl (hl V hV).1 j (sk_DG_subset_sk_DJ p j b hf') (V.pow_mem hv i), rf_tr_comm]
    simp only [tr, LinearMap.coe_mk, AddHom.coe_mk, pow_succ]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_range_sub (fun i => CorrectedNilpotentPart T l f' (v ^ i) - RightDefectOperator y f' (v ^ i)),
    h0 _ (V'.pow_index_mem v), h0 _ (by simp), sub_zero]

end AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
