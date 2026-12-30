import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceTowers
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface
open AbsoluteGrothendieck.L0 (NoStableNoncuspidalProcyclic)
open AbsoluteGrothendieck.L1 (IsCurve1)
variable (p : ℕ) [Fact p.Prime]

def LocalTheoremWithoutWeights : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → CurveSurfaceGroup.Act p ρ1 ρ → H2G p ρ1 a b →
    UniformWeights.HasHodgeTateMetabelianJets p ρ → NoStableNoncuspidalProcyclic p ρ1 (nil F) → IsCurve1 p ρ1 (nil F) g
def EquivalenceWithoutWeights : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup F)), ProP p F → SurfSys p ⊤ g a b → CurveSurfaceGroup.Act p ρ1 ρ → NoStableNoncuspidalProcyclic p ρ1 (nil F) →
    ((openSubgroupHomologyHodgeTate p H0 F ρ ∧ H2G p ρ1 a b ∧ HasHodgeTateSection₂ p ρ1) ↔ IsCurve1 p ρ1 (nil F) g)

end AbsoluteGrothendieck.ClosedSurfaceTowers
