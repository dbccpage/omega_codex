import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.IntermediateStatements

namespace AbsoluteGrothendieck.ClosedSurfaceTowers
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.L1 (IsCurve1)
variable (p : ℕ) [Fact p.Prime]

def CompleteCurveSecondHomologyCyclotomicActionAtEveryPrime : Prop := 2 ≤ p → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)),
    SurfSys p ⊤ g a b → IsCurve1 p ρ1 (nil F) g → H2G p ρ1 a b

end AbsoluteGrothendieck.ClosedSurfaceTowers
