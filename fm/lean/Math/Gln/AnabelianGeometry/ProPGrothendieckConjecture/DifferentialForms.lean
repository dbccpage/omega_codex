import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.TowerClasses.Statement

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (Arith)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers (GaloisSemidirectProduct Pre0 SplitWeightOneHoms GaloisTheoryStatement closedSurfaceTowers_Gal closedSurfaceTowers_Pnt)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers (Spn DimensionStatement closedSurfaceTowers_Dim)
open AbsoluteGrothendieck.ClosedSurfaceTowers (gV Ind)
open AbsoluteGrothendieck.CrossedProductTowers (LogFormPullbackAt)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N (RamifiedPretower Pts1 DifferentialOfCharacter)
section
variable (p : ℕ) [Fact p.Prime]
def KeyPointsOfMetabelianJets : Prop := ∀ (X : Base p) (A : Arith X), UniformWeights.HasHodgeTateMetabelianJets p X.ρ → Pts1 A
def FormMapInjective : Prop := ∀ (X : Base p) (A : Arith X) (P : RamifiedPretower A) (V : Subgroup X.F), IsOpen (V : Set X.F) →
  ∀ w ∈ SplitWeightOneHoms A V, P.IsSplitFormOfHom V w 0 → ∀ v ∈ P.D ⊓ V, w v = 0
def FormsSpanStatement : Prop := ∀ (X : Base p) (A : Arith X) (P : RamifiedPretower A) (V : Subgroup X.F), P.D = ⊤ → IsOpen (V : Set X.F) → V.Normal →
  (∀ N : Subgroup X.F, IsOpen (N : Set X.F) → N ≤ V → P.SplitFormRatioField V ≤ P.SplitFormRatioField N) ∧ (∀ d, ∀ z ∈ P.SplitFormRatioField V, P.a d z ∈ P.SplitFormRatioField V) ∧
  ∀ d, (∀ z ∈ P.SplitFormRatioField V, P.a d z = z) ↔ d ∈ V
def FormDimensionCount : Prop := ∀ (X : Base p) (A : Arith X) (P : RamifiedPretower A) (V : Subgroup X.F), Pts1 A → P.D = ⊤ → IsOpen (V : Set X.F) → V.Normal →
  ∃ n ≤ V.index * (X.g - 1) + 1, IsFunctionFieldOfGenus (Qb p) (P.SplitFormRatioField V) n
def FormMapNatural : Prop := ∀ (X : Base p) (A : Arith X) (P P' : RamifiedPretower A) (j : P.KK →ₐ[Qb p] P'.KK) (V : Subgroup X.F), P.D = ⊤ → P'.D = ⊤ →
  (∀ d z, j (P.a d z) = P'.a d (j z)) → IsOpen (V : Set X.F) → (P.SplitFormRatioField V).map j = P'.SplitFormRatioField V
def TOW : Prop := ∀ (X : Base p) (A : Arith X) (T : BranchedGaloisCover (Qb p) X.F) (r : A.G1 →* RingAut T.KK), IsContinuousActionFixing p T A.ρ1 r ∅ →
  ∃ (P : RamifiedPretower A) (e : P.KK ≃ₐ[Qb p] T.KK), P.D = ⊤ ∧ ∀ d z, e (P.a d z) = T.af d (e z)
end
end ProPGrothendieck
