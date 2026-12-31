import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.FinitelyManyValuesInduced
import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.MapWithoutInertia
import Gln.AnabelianGeometry.Foundations.Statements.GraphsOfMaps.OneZeroOnePole
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RobbaRing.FrobeniusConnectionModules
import Gln.AnabelianGeometry.Foundations.Statements.GraphsOfMaps.TwoRoots
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RobbaRing.GL2Factorization
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ContinuousCocycles.Defs

namespace PadicSections
namespace G
namespace TripodCharacterSums

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums AffineCurveCorrespondences FrobeniusConnectionModule

noncomputable section

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p] (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K))
def InfinitelyManyFrobeniusToZeros (f : HE.Cl K) : Prop := {v : ValuationSubring X.F | ∃ (w w' : ValuationSubring (HE.Cl K)) (n : ℕ), ∃ q ∈ C, w.comap (algebraMap X.F (HE.Cl K)) = v ∧ w'.valuation f < 1 ∧
  HE.Fr p q.1 w n ∧ HE.Fr p q.2 w' n}.Infinite
def IsSurjectiveTripodCorrespondence (a : ℕ) (y : HE.Cl K) : Prop := FiniteDimensional K X.F ∧ Y.IsAdmissibleCurve p a ∧ IsGraphOfMapOverConstants p l X Y C ∧ IsTripodCoordinate p Y a y ∧ ∀ g' ∈ GeometricGaloisSubgroup₃ p Y, ∃ g, (g, g') ∈ C
def I3 (y : HE.Cl K) : Prop := InfinitelyManyFrobeniusToZeros p X C y ∧ InfinitelyManyFrobeniusToZeros p X C (1 - y) ∧ InfinitelyManyFrobeniusToZeros p X C y⁻¹
def InertiaMapsToInertiaPowers (e : ℕ) : Prop := ∀ w, Gd X.F X.S w → ∀ q ∈ C, HE.InertAt q.1 w → ∃ w', ∃ i ∈ Y.G, HE.InertAt i w' ∧ (i ^ l ^ e)⁻¹ * q.2 ∈ GeometricProLKernelSet p l Y
def CorrespondenceLifting : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y Y' : Cv K) C, FiniteDimensional K X.F → FiniteDimensional K Y'.F → IsGraphOfMapOverConstants p l X Y C → Y.F ≤ Y'.F → GeometricProLKernelSet p l Y ⊆ GeometricProLKernelSet p l Y' →
  ∃ (X' : Cv K) (C' : Subgroup (HE.GK K × HE.GK K)), FiniteDimensional K X'.F ∧ X.F ≤ X'.F ∧ IsGraphOfMapOverConstants p l X' Y' C' ∧ (∀ q ∈ C, q.2 ∈ Y'.G → q ∈ C') ∧
    (∀ g ∈ X'.G, ∃ g' ∈ Y'.G, (g, g') ∈ C) ∧ ∀ f, InfinitelyManyFrobeniusToZeros p X C f → InfinitelyManyFrobeniusToZeros p X' (C ⊓ C') f
def F0a : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) C a y (m : ℕ), FiniteDimensional K X.F → Y.IsAdmissibleCurve p a → IsGraphOfMapOverConstants p l X Y C → IsTripodCoordinate p Y a y → Two p l X Y C m →
  (∃ S : Set (ValuationSubring X.F), S.Finite ∧ KillsInertiaAtGoodPlaces ⟨X.F, S⟩ C) ∨ ∃ (X' Y' : Cv K) (C' : _) (a' : ℕ) (y' : HE.Cl K), IsSurjectiveTripodCorrespondence p l X' Y' C' a' y' ∧ InfinitelyManyFrobeniusToZeros p X' C' (1 - y')
def F0b : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) C a y, IsSurjectiveTripodCorrespondence p l X Y C a y → InfinitelyManyFrobeniusToZeros p X C (1 - y) → ∃ (X' Y' : Cv K) (C' : _) (a' : ℕ) (y' : HE.Cl K), IsSurjectiveTripodCorrespondence p l X' Y' C' a' y' ∧ I3 p X' C' y'
def F0c : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) C a y (N : ℕ), IsSurjectiveTripodCorrespondence p l X Y C a y → I3 p X C y → ¬ p ∣ N →
  ∃ (X' Y' : Cv K) (C' : _) (a' : ℕ), IsSurjectiveTripodCorrespondence p l X' Y' C' a' y ∧ I3 p X' C' y ∧ X'.IsAdmissibleCurve p a' ∧ N ∣ p ^ a' - 1
def InertiaPowersOffFiniteSet : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) C a y (e : ℕ), IsSurjectiveTripodCorrespondence p l X Y C a y → ∃ S : Set (ValuationSubring X.F), S.Finite ∧ InertiaMapsToInertiaPowers p l ⟨X.F, S⟩ Y C e
def ForallCorrespondenceRepresentation (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (_ Y : Cv K) (_ : Subgroup (HE.GK K × HE.GK K)) (_ : ℕ) (m : Type) [Fintype m] [DecidableEq m]
    (_ : Y.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)), Prop) : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) C (a e : ℕ) y (m : Type) [Fintype m] [DecidableEq m]
  (W : Y.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)), IsSurjectiveTripodCorrespondence p l X Y C a y → X.IsAdmissibleCurve p a → InertiaMapsToInertiaPowers p l X Y C e → Rp p l Y W → (∀ w (i : Y.G), HE.InertAt i.1 w → W (i ^ l ^ e) = 1) → P p l K X Y C a m W
def PullbackRepresentationExists : Prop := ForallCorrespondenceRepresentation fun p l _ _ _ _ _ X Y C _ _ _ _ W => ∃ V : X.G →* _, Rp p l X V ∧ ∀ (g : X.G) (g' : Y.G), (g.1, g'.1) ∈ C → V g = W g'
def DvQ : Prop := ForallCorrespondenceRepresentation fun p l _ _ _ _ _ X Y C a _ _ _ W => ∀ (𝒪 : ValuationSubring (EllAdicAlgClosure l)) Λ, (∀ w w' g (g' : Y.G) n x, (Gd X.F X.S w ∧ HE.Fr p g w n ∧ (g, g'.1) ∈ C ∨
  ¬ Gd Y.F Y.S w' ∧ HE.Fr p g'.1 w' n) → (W g').val.charpoly.IsRoot x → x ∈ 𝒪) → IsLSeriesOfRepresentation p l Y a W Λ → ∀ n, PowerSeries.coeff n Λ ∈ 𝒪
def OddDimensionalRepOfGL2Exists : Prop := ∀ (l k : ℕ) [Fact l.Prime], ∃ S : G2 l →* Matrix.GeneralLinearGroup (Fin (2 * k + 1)) (EllAdicAlgClosure l), (∀ i j, ∃ f : MvPolynomial (Fin 2 × Fin 2) ℤ,
  ∀ B : G2 l, (S B).val i j = MvPolynomial.aeval (fun q => B.val q.1 q.2) f / B.val.det ^ k) ∧ ∀ (B : G2 l) (x x' : EllAdicAlgClosure l), B.val.trace = x + x' → B.val.det = x * x' →
    (S B).val.charpoly = ∏ j : Fin (2 * k + 1), (Polynomial.X - Polynomial.C ((x / x') ^ k * (x' / x) ^ (j : ℕ)))
def CorrespondenceIntegralRepLemma : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) C (a e : ℕ) y (ρ : Y.G →* G2 l) (𝒪 : ValuationSubring (EllAdicAlgClosure l)), IsSurjectiveTripodCorrespondence p l X Y C a y → I3 p X C y → X.IsAdmissibleCurve p a → InertiaMapsToInertiaPowers p l X Y C e →
  Rp p l Y ρ → (∀ w (i : Y.G), HE.InertAt i.1 w → ρ (i ^ l ^ e) = 1) → (∀ w g (g' : Y.G) n, Gd X.F X.S w → HE.Fr p g w n → (g, g'.1) ∈ C → TraceSquaredDivDet l (ρ g') ∈ 𝒪) →
  (∀ w (g : Y.G) n, Gd Y.F Y.S w → HE.Fr p g.1 w n → IsAlgebraic ℚ (TraceSquaredDivDet l (ρ g))) → ∀ w (g : Y.G) n, Gd Y.F Y.S w → HE.Fr p g.1 w n → TraceSquaredDivDet l (ρ g) ∈ 𝒪
def ConstantTwistExists₂ : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X : Cv K) a (V : X.G →* G2 l), X.IsAdmissibleCurve p a → Rp p l X V → IsGeometricallyIrreducibleRep p l X V → ∃ (X' : Cv K) (a' : ℕ) (h : X'.G ≤ X.G) (V' : X'.G →* G2 l),
  IsConstantFieldExtension₃ p X a' X' ∧ Rp p l X' V' ∧ IsGeometricallyIrreducibleRep p l X' V' ∧ IsNormUpToTorsion p l X' (dt l V') ∧ ∀ g : X'.G, TraceSquaredDivDet l (V' g) = TraceSquaredDivDet l (V ⟨g.1, h g.2⟩)
def FrobeniusRingOrderLemma : Prop := ForallFrameData fun p _ K _ _ E a F₁ S₁ y A ι d H τ δ => ∀ Y r (m : Fin r → A.Γ) o (h : ℕ), FrameCharacterData p E a ι F₁ S₁ y Y m d τ δ o → A.π ^ (2 * h) ∣ (A.Q : A.Γ) →
  (¬ PlaceExceptionCondition F₁ fun w => ∀ (g : H) (n : ℕ), g.1 ∈ F₁.fixingSubgroup → HE.Fr p g.1 w (a * n) → ¬ pw p E (kF (K := K) p) ^ (h * n) ∣ τ g) →
  ∀ w (g : H) (n : ℕ), Gd F₁ S₁ w → g.1 ∈ F₁.fixingSubgroup → HE.Fr p g.1 w (a * n) → pw p E (kF (K := K) p) ^ (h * n) ∣ τ g
def RankTwoResidueMapLemma : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X : Cv K) a (V : X.G →* G2 l) (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p), X.IsAdmissibleCurve p a → Rp p l X V → IsGeometricallyIrreducibleRep p l X V → IsLocalHom r₀ →
  {v : ValuationSubring X.F | ∃ w n, ∃ g : X.G, w.comap (algebraMap X.F (HE.Cl K)) = v ∧ HE.Fr p g.1 w n ∧ TraceSquaredDivDet l (V g) ∈ 𝒪}.Infinite →
  ∃ S : Set (ValuationSubring X.F), S.Finite ∧ X.S ⊆ S ∧ ∀ w (g : X.G) n, Gd X.F S w → HE.Fr p g.1 w n → TraceSquaredDivDet l (V g) ∈ 𝒪
def FrobeniusAtZerosFiniteCase : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) C a y, IsSurjectiveTripodCorrespondence p l X Y C a y → ¬ I3 p X C y
def FrobeniusAtZerosFiniteness : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) C a y (m : ℕ), FiniteDimensional K X.F → Y.IsAdmissibleCurve p a → IsGraphOfMapOverConstants p l X Y C → IsTripodCoordinate p Y a y → Two p l X Y C m →
  ∃ S : Set (ValuationSubring X.F), S.Finite ∧ KillsInertiaAtGoodPlaces ⟨X.F, S⟩ C
def FrobeniusAtZerosReductionOne : Prop := CuspExponentStatement → DCv → TripodClosedSubgroupCriterion → DLn → CorrespondenceLifting → F0a
def FrobeniusAtZerosReductionTwo : Prop := DCv → DLn → CorrespondenceLifting → F0b
def FrobeniusAtZerosReductionThree : Prop := CorrespondenceLifting → F0c
def InertiaPowersReduction : Prop := CuspExponentStatement → DCt → DLn → InertiaPowersOffFiniteSet
def FrobeniusAtZerosOfTraceFormula : Prop := CocyclesFiniteDimConjExists → TraceFormulaAsLSeries → DLn → DCj → PullbackRepresentationExists → DvQ
def FrobeniusAtZerosReductionFive : Prop := DLn → DCj → PowerSumsDetermineMultiset₄ → OddDimensionalRepOfGL2Exists → DvQ → CorrespondenceIntegralRepLemma
def ConstantTwistReduction : Prop := CharactersGeometricallyFinite → ConstantTwistExists₂
def FrobeniusRingOrderReduction : Prop := A1 → A2 → A3 → A4 → A6a → A6b → OrdinaryCriterionOnMatrix → FrobeniusRingOrderLemma
def ScOf : Prop := ConstantTwistExists₂ → FrobeniusRingOrderLemma → FrobeniusConnectionInput → RankTwoResidueMapLemma
def Fn1Of : Prop := ExistsResidueMapAndLift → KroneckerCyclotomicLemma → CharacterSumRepresentationExists → InertiaPowerActsTrivially → TraceSquaredDivDetIntegralAtZero → FrobeniusEigenvaluesAtPoint → CharacterSumRepIrreducible → FrobeniusValuesInfinitude → F0c → InertiaPowersOffFiniteSet → PullbackRepresentationExists → CorrespondenceIntegralRepLemma → RankTwoResidueMapLemma → FrobeniusAtZerosFiniteCase
def FrobeniusAtZerosFinitenessReduction : Prop := F0a → F0b → FrobeniusAtZerosFiniteCase → FrobeniusAtZerosFiniteness
def CaseWithoutFiniteSetReduction : Prop := FrobeniusAtZerosFiniteness → DCu → GraphDichotomy → CaseWithoutFiniteSet

end

end TripodCharacterSums
end G
end PadicSections
