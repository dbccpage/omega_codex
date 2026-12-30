import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.MagnusExpansion.MonoidExpansion
namespace AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem magnusCoordinateDifferences_holds : MagnusCoordinateDifferences p := pol0_aux p

theorem polynomialFunctionsSpan_holds₂ : PolynomialFunctionStatement p := by
  refine ⟨magnusCoordinateDifferences_holds p, fun F _ _ _ _ _ _ R b μ hF hb hμ => ⟨dense_submonoid_closure_freeProPBasis p b hF hb, ?_⟩⟩
  intro K _ _ _ _ ι hι n f hf hD
  have hc : Continuous fun y => ∑ w : W0 R n, ι (μ y w.1) * dif (bw b w.1) f :=
    continuous_finsetSum _ fun w _ => (hι.comp (hμ.1 w.1)).mul continuous_const
  have e := Continuous.ext_on (dense_submonoid_closure_freeProPBasis p b hF hb) hf hc fun y hy => by
    rw [eq_sum_wordsLengthLe_magnus_mul_dif p hμ ι n y hy f hD n le_rfl]
    exact AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.sum_wordsLengthLe_eq_sum_subtype n (fun w => ι (μ y w) * dif (bw b w) f)
  exact fun y => congrFun e y

end
end AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂
