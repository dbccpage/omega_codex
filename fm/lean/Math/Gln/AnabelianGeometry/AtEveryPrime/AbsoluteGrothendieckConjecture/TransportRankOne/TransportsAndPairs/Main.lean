import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ArithmeticSymmetry
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.TransportClusters
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ConjugationSymmetry
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.TransportLift
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ScaledLattices
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.SelfTransport

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem transportsAndPairs_reduction_atEveryPrime : Pair_Of_atEveryPrime p := fun hEx hEm hCL hSt hH1 hTR =>
  ⟨fun X X1 M M1 z z1 y N hL => exists_transport_of_latticeMatrix₂_atEveryPrime hEx hEm hH1 X X1 M M1 z z1 y N hL,
    fun X M => ⟨fun v hF hN => exists_symmetry_conj_of_normalizes_atEveryPrime p X M v hF hN, fun A v σ hF hN => exists_arithmetic_symmetry₃_atEveryPrime X M A v σ hF hN,
      fun z => ⟨fun v hv δ => exists_self_transport_conj_atEveryPrime p X M z v hv δ, fun _ _ _ _ _ _ s s1 =>
        ⟨fun t y' N' hσ hφ hL hB => exists_transport_lift_of_block_atEveryPrime hEx hEm hH1 s s1 t y' N' hσ hφ hL hB,
          fun y' N' n hL hB => latticeMatrix_scaled_of_block_atEveryPrime p s s1 y' N' n hL hB, transport_map_cluster_of_compat_atEveryPrime hEx hCL hSt hTR s s1⟩⟩⟩⟩

end

end AbsoluteGrothendieck.TransportRankOne.Pair
