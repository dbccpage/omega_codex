import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.Fullness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.CupProduct.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.PairModule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.WeightOneOccurs


namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fullness_holds_atEveryPrime : Full_Cut_atEveryPrime p := by
  intro X V hVo
  have c0 : Fin X.n := ⟨0, X.hyp.2.1.1⟩
  obtain ⟨-, R, b, -, hb, -⟩ := (magnus_series_data_of_cusp_atEveryPrime p X.H0 X.F X.ρ X.g X.n X.α X.β X.x X.hyp X.w01 c0).2.2 V hVo
  have hb' := WeightOneOccurrence.free_of_top V R b hb
  have hnz := exists_weight_one_ne_zero_atEveryPrime p CupProductCocycle.cup_main_atEveryPrime WeightOneOccurrence.tateTwistNoInvariants_holds_atEveryPrime X.H0 X.F X.ρ X.g X.n X.α X.β X.x X.hyp X.w01 c0 V hVo
  obtain ⟨d, e, act, ab, c, up, hP, -, hFull, hHT⟩ :=
    CleanQuotientHodgeTate.cl_main_atEveryPrime p (WeightLinearAlgebra.stableSubspaceWeightBasis_holds p) WeightOneOccurrence.tateTwistNoInvariants_holds_atEveryPrime X.H0 X.F X.ρ X.hyp.1 X.w01 V V hVo le_rfl R _ hb' hnz
  obtain ⟨D, T, hMod⟩ := cleanPairModule_holds_atEveryPrime p X V d e R _ act ab c up hVo hb' hP hHT
  exact ⟨⟨V, d, e, R, _, ab, D, T, hMod⟩, rfl, hFull⟩

end

end AbsoluteGrothendieck.W71.Ex
