import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.ClosedSurfaceTowers
open AbsoluteGrothendieck.L0 (NoStableNoncuspidalProcyclic)
open AbsoluteGrothendieck.L1 (IsCurve1)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {G1 : Subgroup (padicAbsGaloisGroup p)} {F : Type} [Group F] [TopologicalSpace F]
def J1 (ρ : H0 →* MulAut F) : Prop := ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) →
  Spd p ρ {f : F → ℂ_[p] | IsJetFunctional p V 1 f}
def J1S (ρ1 : G1 →* MulAut F) : Prop :=
  ∃ (G3 : Subgroup (padicAbsGaloisGroup p)) (H3 : Subgroup (padicInertiaSubgroup p)) (ρ3 : G3 →* MulAut F) (ρ : H3 →* MulAut F),
    G3 ≤ G1 ∧ CurveSurfaceGroup.Act p ρ3 ρ ∧ (∀ (τ : G3) (σ : G1), (τ : padicAbsGaloisGroup p) = σ →
      ∃ u : F, ∀ y : F, ρ3 τ y = u * ρ1 σ y * u⁻¹) ∧ J1 p ρ
end

def FirstOrderJetsGiveAllJets : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (s : ℤ → ℕ), SenWeightsSurfaceGroups.Unif p B.ρ s → (∀ k : ℤ, s k = s (1 - k)) →
    J1 p B.ρ → UniformWeights.HasHodgeTateMetabelianJets p B.ρ
def ThetaEigenvalueOnJets : Prop := ∀ B : ClosedSurfaceGroupGalois.L0.Base p, NoStableMaximalProcyclicClass p B.ρ → J1 p B.ρ → UniformWeights.HasHodgeTateMetabelianJets p B.ρ
def LocalTheoremFirstOrderJets : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → CurveSurfaceGroup.Act p ρ1 ρ → H2G p ρ1 a b →
    OnlyWeightsZeroOne p ρ → J1 p ρ → NoStableNoncuspidalProcyclic p ρ1 (nil F) → IsCurve1 p ρ1 (nil F) g
def LocalTheoremFirstOrderJetsAnySection : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → CurveSurfaceGroup.Act p ρ1 ρ → H2G p ρ1 a b →
    OnlyWeightsZeroOne p ρ → J1S p ρ1 → NoStableNoncuspidalProcyclic p ρ1 (nil F) → IsCurve1 p ρ1 (nil F) g
def CurveGroupEquivalence : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup F)), ProP p F → SurfSys p ⊤ g a b → CurveSurfaceGroup.Act p ρ1 ρ → NoStableNoncuspidalProcyclic p ρ1 (nil F) →
    ((openSubgroupHomologyHodgeTate p H0 F ρ ∧ OnlyWeightsZeroOne p ρ ∧ H2G p ρ1 a b ∧ J1S p ρ1) ↔ IsCurve1 p ρ1 (nil F) g)
def ExistsCurveGroupInstance : Prop := p ≠ 2 → ∀ g : ℕ, 2 ≤ g →
    ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) (_ : Group F) (_ : TopologicalSpace F)
      (_ : IsTopologicalGroup F) (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F)
      (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ ∧
      SurfSys p ⊤ g a b ∧ CurveSurfaceGroup.Act p ρ1 ρ ∧ H2G p ρ1 a b ∧ OnlyWeightsZeroOne p ρ ∧ J1 p ρ ∧ IsCurve1 p ρ1 (nil F) g

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
