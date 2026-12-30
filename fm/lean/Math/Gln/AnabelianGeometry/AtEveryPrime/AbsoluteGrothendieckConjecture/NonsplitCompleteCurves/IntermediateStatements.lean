import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.LocalTheoremStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.Statement

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)
open AbsoluteGrothendieck.L1 (IsCurve1)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Sec_Cut_atEveryPrime : Prop := ∀ (X : BaseAtEveryPrime p) (A : ClosedSurfaceGroupGalois.L0.ArithAtEveryPrime X) (T : ClosedSurfaceTowers.CrossedProductTowers.PreAtEveryPrime A),
    ∃ (G3 : Subgroup (padicAbsGaloisGroup p)) (s : G3 →* ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime A), IsOpen (G3 : Set (padicAbsGaloisGroup p)) ∧ Continuous s ∧
      ∀ σ : G3, (((s σ).right : A.G1) : padicAbsGaloisGroup p) = σ

def Trf_Cut_atEveryPrime : Prop := ∀ (X X' : BaseAtEveryPrime p) (A : ClosedSurfaceGroupGalois.L0.ArithAtEveryPrime X) (A' : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.ArithAtEveryPrime X') (φ : X.F ≃* X'.F),
    Continuous φ → (∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ (τ : A.G1) (τ' : A'.G1),
      (τ : padicAbsGaloisGroup p) ∈ U → (τ' : padicAbsGaloisGroup p) = τ → ∃ u : X'.F, ∀ y : X.F, φ (A.ρ1 τ y) = u * A'.ρ1 τ' (φ y) * u⁻¹) →
    (∀ T : ClosedSurfaceTowers.CrossedProductTowers.PreAtEveryPrime A, T.Tower → ∃ T' : AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.PreAtEveryPrime A', T'.Tower) ∧ (ClosedSurfaceTowers.PtsAtEveryPrime A → AbsoluteGrothendieck.ClosedSurfaceTowers.PtsAtEveryPrime A')

def DescentFromOpenSubgroupToExtensionAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (G3 : Subgroup (padicAbsGaloisGroup p)) (ρ3 : G3 →* MulAut π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π →
    Function.Surjective π → ProP p π.ker → 2 ≤ g → SmoothCurveNoNode.Sct π (MulEquiv.refl π.ker) ρ3 →
    IsCurve1 p ρ3 (Fin.elim0 : Fin 0 → π.ker) g → CrossedProductExtension.IsCurveE p π.ker.subtype π (Fin.elim0 : Fin 0 → π.ker) g

def Dsc_Of_atEveryPrime : Prop := CurveGroupIsomorphisms.GroupActionDescentToFieldAtEveryPrime p True → DescentFromOpenSubgroupToExtensionAtEveryPrime p

def Conv_Of_atEveryPrime : Prop := AbsoluteGrothendieck.ClosedSurfaceTowers.N.SmoothCurveGroupNoNodeAtEveryPrime p → LocalConverseProPExtensionAtEveryPrime p

end

end AbsoluteGrothendieck.SurfaceGroupCrossedProduct
