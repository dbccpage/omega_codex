import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.TransportClauses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.MultiplicityInvariance


namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem transportInvariants_of_eta_atEveryPrime (hη : GenusZeroDataExistAtEveryPrime p → ClassesOfPointAtEveryPrime p → EtaExistsUnique p → EtaEmbeddingNaturality p →
    ∀ (X X1 : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (z : PtAtEveryPrime M) (z1 : PtAtEveryPrime M1) (t : TrAtEveryPrime z z1) (x : z.G.CC), z.Cl x → ∀ i l,
      z1.G.io (chi p t.y.σ) * z1.eta (t.map x) i l =
        ∑ i0, ∑ k, z1.G.zp (t.y.q (Pi.single i0 1) i) * t.γ (z.eta x i0 k) * z1.G.io (t.N l k)) : TR_Of_atEveryPrime p :=
  fun hEx hFun hOnS hSec hCL hHy hHyN hT X X1 M M1 z z1 t x =>
    ⟨transport_multiplicity_eq₂_atEveryPrime hEx hFun hOnS hSec hCL hT t x, hη hEx hCL hHy hHyN X X1 M M1 z z1 t x⟩
