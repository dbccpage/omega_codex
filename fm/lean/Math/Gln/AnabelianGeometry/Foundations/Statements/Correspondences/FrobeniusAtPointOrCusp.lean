import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.FinitelyManyPlaces
import Gln.AnabelianGeometry.Foundations.Statements.GraphsOfMaps.OpenMap
import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.FrobeniusAtZeros

namespace PadicSections
namespace G
namespace TripodCharacterSums

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums AffineCurveCorrespondences FrobeniusConnectionModule

noncomputable section

def FrobeniusAtPointOrCuspExists : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (Y : Cv K) (a n : ℕ) (y : HE.Cl K), Y.IsAdmissibleCurve p a → Y.F.toSubfield = SubfieldWithFiniteConstants p {y} a → 1 ≤ n →
  (∀ y₀ : kF (K := K) p, ∃ w : ValuationSubring (HE.Cl K), w.valuation (y - (y₀ : HE.Cl K)) < 1) ∧ (∃ w : ValuationSubring (HE.Cl K), 1 < w.valuation y) ∧ ∀ w : ValuationSubring (HE.Cl K),
    (1 < w.valuation y ∨ ∃ y₀ : kF (K := K) p, y₀ ^ p ^ (a * n) = y₀ ∧ w.valuation (y - (y₀ : HE.Cl K)) < 1) → ∃ g ∈ Y.G, HE.Fr p g w (a * n)
def FrobeniusInertiaRelation : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (w : ValuationSubring (HE.Cl K)) (F i j : HE.GK K) (n : ℕ), FiniteDimensional K Y.F → F ∈ Y.G → i ∈ Y.G → j ∈ Y.G → HE.Fr p F w n →
  HE.InertAt i w → HE.InertAt j w → (i ^ p ^ n)⁻¹ * (F * i * F⁻¹) ∈ GeometricProLKernelSet p l Y ∧ i * j * i⁻¹ * j⁻¹ ∈ GeometricProLKernelSet p l Y
def CorrespondenceSubgroupLemma : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K)) (e : ℕ) (M : Subgroup (HE.GK K)), FiniteDimensional K X.F → FiniteDimensional K Y.F → IsGraphOfMapOverConstants p l X Y C →
  InertiaMapsToInertiaPowers p l X Y C e → IsClosed (M : Set (HE.GK K)) → GeometricProLKernelSet p l Y ⊆ M → (∀ w, ∀ i ∈ Y.G, HE.InertAt i w → i ^ l ^ e ∈ M) → ∀ q ∈ C, q.1 ∈ GeometricProLKernelSet p l X → q.2 ∈ M
def CurveRepresentationLemma : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X : Cv K) (a : ℕ) (m : Type) [Fintype m] [DecidableEq m] (V : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (𝒪 : ValuationSubring (EllAdicAlgClosure l)) Λ, X.IsAdmissibleCurve p a →
  (∀ w (g : X.G) n x, Gd X.F X.S w → HE.Fr p g.1 w n → (V g).val.charpoly.IsRoot x → x ∈ 𝒪) → IsLSeriesOfRepresentation p l X a V Λ → ∀ n, PowerSeries.coeff n Λ ∈ 𝒪
def EigenvectorAtCuspOrKillsInertia : Prop := ForallCorrespondenceRepresentation fun p l _ _ _ _ _ X Y C a _ _ _ W => ∀ (g₀ : Y.G) T (z : GeometricCocycles p l Y W) (x : EllAdicAlgClosure l), HasFrobeniusDegree₃ p g₀.1 a → IsCocycleConjugation p l Y W g₀ T → T z = x • z →
  (∃ w, ∃ F : Y.G, ¬ Gd Y.F Y.S w ∧ HE.Fr p F.1 w a ∧ (W F).val.charpoly.IsRoot ((p : EllAdicAlgClosure l) ^ a * x)) ∨ ∀ g (g' : Y.G), (g, g'.1) ∈ C → g ∈ GeometricProLKernelSet p l X → z.1 g' = 0
def CorrespondenceCuspLemmaOne : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K)) (a m : ℕ) (y : HE.Cl K), FiniteDimensional K X.F → Y.IsAdmissibleCurve p a → IsGraphOfMapOverConstants p l X Y C → IsTripodCoordinate p Y a y →
  Two p l X Y C m → ∃ (r : HE.Cl K) (Y' : Cv K) (a' : ℕ) (v₁ v₂ : ValuationSubring (HE.Cl K)), IsTowerLayer₃ p l Y Y' a' ∧ Y'.F.toSubfield = SubfieldWithFiniteConstants p {r} a' ∧ (∀ v, v.valuation r < 1 → ¬ Gd Y'.F Y'.S v) ∧
    1 < v₁.valuation r ∧ v₂.valuation (r - 1) < 1 ∧ ∃ q₁ ∈ C, ∃ q₂ ∈ C, q₁.2 ∈ Y'.G ∧ q₂.2 ∈ Y'.G ∧ HE.InertAt q₁.2 v₁ ∧ HE.InertAt q₂.2 v₂ ∧ ¬ Gd Y'.F Y'.S v₁ ∧ ¬ Gd Y'.F Y'.S v₂ ∧ ActsTriangularlyOnTwoRoots l r q₁.2 q₂.2
def CorrespondenceCuspLemmaTwo : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y Y' : Cv K) (C : Subgroup (HE.GK K × HE.GK K)) (a a' : ℕ) (r : HE.Cl K), FiniteDimensional K X.F → Y.IsAdmissibleCurve p a → IsGraphOfMapOverConstants p l X Y C → IsTowerLayer₃ p l Y Y' a' →
  Y'.F.toSubfield = SubfieldWithFiniteConstants p {r} a' → (∃ S : Set (ValuationSubring X.F), S.Finite ∧ KillsInertiaAtGoodPlaces ⟨X.F, S⟩ C) ∨ InfinitelyManyFrobeniusToZeros p X C r⁻¹ ∨
    ∃ t ∈ HE.kSet (K := K) p, (∀ v, v.valuation (r - t) < 1 → ¬ Gd Y'.F Y'.S v) ∧ InfinitelyManyFrobeniusToZeros p X C (r - t)
def OpenOvergroupOfGeometricGroup : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (Y : Cv K) (U : Subgroup (HE.GK K)), IsOpen (U : Set (HE.GK K)) → GeometricGaloisSubgroup₃ p Y ≤ U →
  ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ g ∈ Y.G, (∀ c : HE.Cl K, c ^ p ^ a₀ = c → g c = c) → g ∈ U
def PullbackRepresentationReduction : Prop := CorrespondenceSubgroupLemma → PullbackRepresentationExists
def FrobeniusAtCuspReductionTwo : Prop := FrobeniusAtPointOrCuspExists → FrobeniusInertiaRelation → CorrespondenceSubgroupLemma → EigenvectorAtCuspOrKillsInertia
def FrobeniusAtCuspOfTraceFormula : Prop := CocyclesFiniteDimConjExists → TraceFormulaAsLSeries → FrobeniusAtPointOrCuspExists → PullbackRepresentationExists → CurveRepresentationLemma → EigenvectorAtCuspOrKillsInertia → DvQ
def FrobeniusAtCuspReductionThree : Prop := TripodClosedSubgroupCriterion → DFl → DLn → CorrespondenceLifting → CorrespondenceCuspLemmaOne → CorrespondenceCuspLemmaTwo → F0a
def WeilBoundOfCoordinateFunctions : Prop := AuxiliaryStatementTwentyEight → WeilBoundTraceSums

end

end TripodCharacterSums
end G
end PadicSections
