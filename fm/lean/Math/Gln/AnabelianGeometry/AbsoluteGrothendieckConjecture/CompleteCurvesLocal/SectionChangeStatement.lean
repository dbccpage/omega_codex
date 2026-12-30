import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceTowers
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.L0 (NoStableNoncuspidalProcyclic)
variable (p : ℕ) [Fact p.Prime]

def Tw_Cut : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup F)) (G3 : Subgroup (padicAbsGaloisGroup p)) (H3 : Subgroup (padicInertiaSubgroup p)) (ρ3 : G3 →* MulAut F)
    (ρ' : H3 →* MulAut F), GalHypS p H0 F ρ → CurveSurfaceGroup.Act p ρ1 ρ → H2G p ρ1 a b → OnlyWeightsZeroOne p ρ → G3 ≤ G1 →
    CurveSurfaceGroup.Act p ρ3 ρ' → (∀ (τ : G3) (σ : G1), (τ : padicAbsGaloisGroup p) = σ → ∃ u : F, ∀ y : F, ρ3 τ y = u * ρ1 σ y * u⁻¹) →
    GalHypS p H3 F ρ' ∧ H2G p ρ3 a b ∧ OnlyWeightsZeroOne p ρ' ∧ (NoStableNoncuspidalProcyclic p ρ1 (nil F) → NoStableNoncuspidalProcyclic p ρ3 (nil F))

end AbsoluteGrothendieck.ClosedSurfaceTowers
