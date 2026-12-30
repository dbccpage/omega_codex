import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteDeterminantTwist.Degree
namespace PadicSections.G.PurityGeneralLinear
open FunctionFieldLanglands LocalSystemEquidistribution
theorem finiteDeterminantTwist_of_rankOne (hc : HCh) (hp : Pts) (hD : CurveAsChartDictionary) (h1 : WeightZeroRankOne) : K0 := by
  refine finiteDeterminantTwist_of_nonempty_places (fun ka K _ _ _ _ hF => ?_) hc hp hD h1
  obtain ⟨t, ht, -⟩ := hF.2.1
  obtain ⟨V, hV, h⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure ka K).toSubring) fun h => ht (IsIntegral.isAlgebraic h)
  exact ⟨⟨V, fun c => hV (isIntegral_algebraMap (R := ka) (A := K) (x := c)), fun e => h (e ▸ ValuationSubring.mem_top _)⟩⟩
end PadicSections.G.PurityGeneralLinear
