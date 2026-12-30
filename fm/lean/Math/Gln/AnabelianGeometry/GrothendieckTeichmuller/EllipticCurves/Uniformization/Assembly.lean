import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Cut
namespace PadicSections.GrothendieckTeichmullerTheory
theorem step_of (l : BaseFacts) (el : InverseLimitImplication) (qd : TeichmullerClauseB) (a1 : ProfiniteLoopLemmas.A1) (a3 : ProfiniteLoopLemmas.A3) (a4 : ProfiniteLoopLemmas.LoopLemmaImplication) (xc : X.DataClosure) (xf : X.ThreefoldGroupEmbedding) (xg : X.FloorsStatement) (xk : X.RulingCurveGeneration)
    (xb : X.LocalModelProperties₂) (y : Y.Top) (d1 : X.D1) (d2 : X.D2) (d3 : X.D3) (d4 : X.D4) : InductionStep₂ := by
  obtain ⟨xm, -, x3, x4, xp, x5⟩ := y ⟨l, xc, xg, xk⟩
  exact d4 (x5 xc xf xg xb xk xm x3 x4 xp (a4 a1 a3)) d1 d2 d3 l.ge el qd
end PadicSections.GrothendieckTeichmullerTheory
