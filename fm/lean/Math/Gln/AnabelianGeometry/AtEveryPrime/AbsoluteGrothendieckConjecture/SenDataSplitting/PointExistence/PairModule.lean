import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.PairModule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.Statements


namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cleanPairModule_holds_atEveryPrime : CleanPairModule₂AtEveryPrime p := by
  intro X V d e R b act ab c up hV hb hP hHT
  have hBas : Bas p V V b (Fin.elim0 : Fin 0 → X.F) :=
    ⟨le_rfl, hb, fun k => k.elim0, fun y hy hy' => absurd hy hy'⟩
  obtain ⟨D, U, hF, hG⟩ := X.good V V hV R 0 b Fin.elim0 hBas (d + 1 + e) act ab hP hP.2.1
  have hp3 : 2 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    have hne : 2 ≤ p := X.hyp.1.1
    omega
  obtain ⟨H1, T0, n1, c', hSen⟩ := O.galoisDataGivesSenOperator_powerSeries_atEveryPrime p hp3 d e act c up hHT R act.G U hG
  exact ⟨D, T0, hV, hb, act, c, up, U, hP, hF, hHT, act.G, H1, n1, c', hG, hSen⟩

end

end AbsoluteGrothendieck.W71.Ex
