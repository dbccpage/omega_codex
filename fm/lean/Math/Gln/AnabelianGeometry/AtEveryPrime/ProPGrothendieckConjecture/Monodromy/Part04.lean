import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Part04
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleCaseStatements


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas
open Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)

def ForAllAutomorphismActionsAtEveryPrime (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroupAtEveryPrime p) (E : Type) [Group E] [TopologicalSpace E], (E →* MulAut Y.Q) → Prop) : Prop := SO.ForallSurfaceGroupsAtEveryPrime fun p _ Y => SO.FiniteOrbits₃.ForallProfiniteActions Y.Q fun E _ _ α => Kw p α → T p Y E α

def WeightsGiveSimplePartsAtEveryPrime : Prop := ForAllAutomorphismActionsAtEveryPrime fun p _ _ _ _ _ α => OpenSubgroupCharacterStatement (IsSimpleOnOpenSubgroups₂ (p := p) α)

def E8AtEveryPrime : Prop := SO.ForallSurfaceGroupsAtEveryPrime fun p _ Y => SO.FiniteOrbits₃.ForallProfiniteActions Y.Q fun E _ _ α => ∀ r : E →* padicAbsGaloisGroup p, Continuous r → IsOpen (r.range : Set (padicAbsGaloisGroup p)) → r.ker.map α = MulAut.conj.range → OpenSubgroupCharacterStatement (HasWeightsZeroOneAlong₂ α r) → SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (α ·) r Set.univ

end ProPGrothendieck.MonodromyTensorLemmas
