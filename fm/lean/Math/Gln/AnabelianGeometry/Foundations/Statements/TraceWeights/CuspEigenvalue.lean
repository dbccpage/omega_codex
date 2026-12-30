import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.TraceWeights.Part01
import Gln.AnabelianGeometry.Foundations.Statements.TraceWeights.PointCoordinates
import Gln.AnabelianGeometry.Foundations.Curves.TowerPoints.Chains
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TowerPoints.UnramifiedTwists
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.LocallyCuspidal
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.CoordinateChange
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.SectionStatements
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusPlaces.HermiteFrobeniusStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTraceWeights

open TwoAdicTowerPoints UnramifiedTowerFamily B HR GenusZeroSpecialisation Fin0
open Classical

def LegendreCurve {K : Type} [Field K] (l : K) : WeierstrassCurve.Affine K := ⟨0, -(1 + l), 0, l, 0⟩

def IsNormalizedTateBasis {K : Type} [Field K] (l : K) (P : ℕ → Fin 2 → (LegendreCurve l).Point) : Prop :=
  Tq P ∧ co (P 1 0) = some (0, 0) ∧ co (P 1 1) = some (1, 0)

def L0 : Prop := ∀ (K : Type) [Field K] (l : K) (P : ℕ → Fin 2 → (LegendreCurve l).Point), (2 : K) ≠ 0 → l ≠ 0 → l ≠ 1 →
  IsNormalizedTateBasis l P → ∀ (n : ℕ) (Q : (LegendreCurve l).Point), 2 ^ n • Q = 0 → ∃ a : Fin 2 → ℤ, Q = ∑ i, a i • P n i

def IsLegendreTateRepresentation (P : ℕ → Fin 2 → (LegendreCurve (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ))).Point) (r : TripodPairGroup ℚ 2 →* GL (Fin 2) ℤ_[2]) : Prop :=
  IsNormalizedTateBasis (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ)) P ∧ Continuous r ∧ ∀ e, M2 (r e) ∧ ActsByTwoAdicMatrix P ⇑e.1.2 (r e)

def NormalizedTateBasisExists : Prop := ∃ P : ℕ → Fin 2 → (LegendreCurve (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ))).Point, IsNormalizedTateBasis (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ)) P

def L1 : Prop := ∃ (P : ℕ → Fin 2 → (LegendreCurve (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ))).Point) (r : TripodPairGroup ℚ 2 →* GL (Fin 2) ℤ_[2]), IsLegendreTateRepresentation P r

def ForallLegendreRepresentation (X : (ℕ → Fin 2 → (LegendreCurve (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ))).Point) → (TripodPairGroup ℚ 2 →* GL (Fin 2) ℤ_[2]) → Prop) : Prop :=
  ∀ (P : ℕ → Fin 2 → (LegendreCurve (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ))).Point) (r : TripodPairGroup ℚ 2 →* GL (Fin 2) ℤ_[2]), IsLegendreTateRepresentation P r → X P r

def EqUpToSign (A B : GL (Fin 2) ℤ_[2]) : Prop := A = B ∨ A = -B

def L2 : Prop := ForallLegendreRepresentation fun _ r => ∀ (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring (TM ℚ 2)) (x : HE.Cl ℚ)
  (k : Type) [Field k] (ρ : u →+* k) (hx : x ∈ u), u.valuation (2 : HE.Cl ℚ) = 1 → LiesOverResiduePoint 2 u V x →
  (∀ c, ρ c = 0 ↔ u.valuation c.1 < 1) →
  ∃ P' : ℕ → Fin 2 → (LegendreCurve (ρ ⟨x, hx⟩)).Point, IsNormalizedTateBasis (ρ ⟨x, hx⟩) P' ∧ ∀ (e : TripodPairGroup ℚ 2) (φ : k → k), PreservesValuationSubring e V →
    (∀ c c' : u, Tpi ℚ 2 e c.1 = c'.1 → φ (ρ c) = ρ c') → ActsByTwoAdicMatrix P' φ (r e)

def LegendreFrobeniusTrace : Prop := ForAllOddPrimePlaces fun p u => ∀ (m : ℕ) (l : ClosureResidueField u) (P : ℕ → Fin 2 → (LegendreCurve l).Point) (A : GL (Fin 2) ℤ_[2]),
  1 ≤ m → l ^ p ^ m = l → l ≠ 0 → l ≠ 1 → IsNormalizedTateBasis l P → ActsByTwoAdicMatrix P (· ^ p ^ m) A →
    A.1.trace = ((aq (p ^ m) l : ℤ) : ℤ_[2]) ∧ A.1.det = (p : ℤ_[2]) ^ m

def LandenTraceIdentity : Prop := ForAllOddPrimePlaces fun p u => ∀ (m : ℕ) (z x : ClosureResidueField u), 1 ≤ m → z ^ (p ^ m - 1) = 1 → z ^ 2 ≠ 1 →
  4 * z * x = (1 + z) ^ 2 → aq (p ^ m) x ^ 2 = aq (p ^ m) (z ^ 2) ^ 2

def IsOpenContinuousSection (W : Subgroup (HE.GK ℚ)) (s : W →* TripodPairGroup ℚ 2) : Prop :=
  IsOpen (W : Set (HE.GK ℚ)) ∧ Continuous s ∧ ∀ g, Tpi ℚ 2 (s g) = g.1

def IsInertiaElementAt₂ (u : ValuationSubring (HE.Cl ℚ)) (e : TripodPairGroup ℚ 2) : Prop := IsOddPlace u ∧ HE.InertAt (Tpi ℚ 2 e) u

def L3 : Prop := ForallLegendreRepresentation fun _ r => (∀ e, IsCyclotomicDeterminant (Tpi ℚ 2 e) (r e)) ∧
  ∀ (p f : ℕ) (e : TripodPairGroup ℚ 2) (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring (TM ℚ 2)) (x : HE.Cl ℚ),
    p.Prime → 1 ≤ f → IsOddPlace u → HE.Fr p (Tpi ℚ 2 e) u f → LiesOverResiduePoint 2 u V x → PreservesValuationSubring e V →
      (r e).1.trace = ((aq (p ^ f) (resOr u x) : ℤ) : ℤ_[2])

def IsConjugateUpToSign (A B B' : GL (Fin 2) ℤ_[2]) : Prop := M2 A ∧ EqUpToSign B' (A * B * A⁻¹)

def L4 : Prop := ForallLegendreRepresentation fun _ r => ∀ (e e' : TripodPairGroup ℚ 2) (A : GL (Fin 2) ℤ_[2]), Tpi ℚ 2 e = Tpi ℚ 2 e' → IsConjugateUpToSign A (r e) (r e') →
  ∀ y : TM ℚ 2, y ^ 2 = (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ)) ∨ y ^ 2 = 1 - (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ)) → e.1.2 y = e'.1.2 y

def L5 : Prop := ForallLegendreRepresentation fun _ r => ∀ (e : TripodPairGroup ℚ 2) (u : ValuationSubring (HE.Cl ℚ)), IsInertiaElementAt₂ u e → (CentralizesProjectionKernel₂ e → r e = 1) ∧
  ∀ (i : Fin 3) (V : ValuationSubring (TM ℚ 2)), CuP 2 i V → PreservesValuationSubring e V → (r e).1.trace ^ 2 = 4 ∧
    (¬ CentralizesProjectionKernel₂ e → r e ^ 2 ≠ 1 ∧ ∀ (e' : TripodPairGroup ℚ 2) (A : GL (Fin 2) ℤ_[2]) (i' : Fin 3) (V' : ValuationSubring (TM ℚ 2)),
      IsInertiaElementAt₂ u e' → CuP 2 i' V' → PreservesValuationSubring e' V' → IsConjugateUpToSign A (r e) (r e') → i' = i)

def G1 : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (s : W →* TripodPairGroup ℚ 2), IsOpenContinuousSection W s → ∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)),
  IsInertiaElementAt₂ u (s g) → ∃ (i : Fin 3) (V : ValuationSubring (TM ℚ 2)), CuP 2 i V ∧ PreservesValuationSubring (s g) V

def MovesTwoPowerRoot (e : TripodPairGroup ℚ 2) (y : TM ℚ 2) : Prop := ∃ (n : ℕ) (z : TM ℚ 2), z ^ 2 ^ n = y ∧ e.1.2 z ≠ z

def G2 : Prop := ∀ (e : TripodPairGroup ℚ 2) (u : ValuationSubring (HE.Cl ℚ)) (i : Fin 3) (V : ValuationSubring (TM ℚ 2)),
  IsInertiaElementAt₂ u e → CuP 2 i V → PreservesValuationSubring e V →
    (¬ CentralizesProjectionKernel₂ e ↔ MovesTwoPowerRoot e (![(tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ)), 1 - (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ)), (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ))] i)) ∧ ¬ MovesTwoPowerRoot e (![1 - (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ)), (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ)), 1 - (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ))⁻¹] i)

def G3 : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (u : ValuationSubring (HE.Cl ℚ)) (x : HE.Cl ℚ),
  IsOpen (W : Set (HE.GK ℚ)) → IsOddPlace u → x ≠ 0 → u.valuation x ≠ 1 →
    ∃ g ∈ W, HE.InertAt g u ∧ ∃ (n : ℕ) (η : HE.Cl ℚ), η ^ 2 ^ n = x ∧ g η ≠ η ∧ g x = x

def L6 : Prop := ForallLegendreRepresentation fun _ r => ∀ (W : Subgroup (HE.GK ℚ)) (r₀ : W →* GL (Fin 2) ℤ_[2])
  (C : WeierstrassCurve.Affine (HE.Cl ℚ)) (P₀ : ℕ → Fin 2 → C.Point),
  IsOpen (W : Set (HE.GK ℚ)) → (∀ g, M2 (r₀ g)) →
  (C.Δ ≠ 0 ∧ (∀ g ∈ W, C.map (g : HE.Cl ℚ →+* HE.Cl ℚ) = C) ∧ Tq P₀ ∧ ∀ g : W, ActsByTwoAdicMatrix P₀ ⇑g.1 (r₀ g)) →
    ∃ (x : HE.Cl ℚ) (V : ValuationSubring (TM ℚ 2)) (s' : W →* TripodPairGroup ℚ 2) (A : GL (Fin 2) ℤ_[2]), IsOpenContinuousSection W s' ∧
      LiesOverResiduePoint 2 ⊤ V x ∧ ∀ g, PreservesValuationSubring (s' g) V ∧ IsConjugateUpToSign A (r₀ g) (r (s' g))

def SectionFrobeniusCondition₂ (S : Set (ValuationSubring ℚ)) (W : Subgroup (HE.GK ℚ)) (s : W →* TripodPairGroup ℚ 2) : Prop :=
  ∀ (p f : ℕ) (g : W) (u : ValuationSubring (HE.Cl ℚ)), p.Prime → 1 ≤ f → Off S u → HE.Fr p g.1 u f →
    ∃ (V : ValuationSubring (TM ℚ 2)) (x : HE.Cl ℚ), LiesOverResiduePoint 2 u V x ∧ PreservesValuationSubring (s g) V

def IsCurveOfSectionAlong (S : Set (ValuationSubring ℚ)) (W : Subgroup (HE.GK ℚ)) (s : W →* TripodPairGroup ℚ 2) (y : TM ℚ 2) (x : HE.Cl ℚ) :
    Prop :=
  x ≠ 0 ∧ x ≠ 1 ∧
  (∀ (g : W) (z : TM ℚ 2) (η : HE.Cl ℚ), z ^ 2 = y ∧ η ^ 2 = x ∨ z ^ 2 = 1 - y ∧ η ^ 2 = 1 - x →
    (s g).1.2 z * (cM 2 (GenusZeroFrobeniusCriterion.a3 ℚ)) η = z * (cM 2 (GenusZeroFrobeniusCriterion.a3 ℚ)) (g.1 η)) ∧
  (∀ u : ValuationSubring (HE.Cl ℚ), Off S u → u.valuation x = 1 ∧ u.valuation (1 - x) = 1) ∧
  (∀ u : ValuationSubring (HE.Cl ℚ), IsOddPlace u → x ∉ u →
    ∃ g : W, HE.InertAt g.1 u ∧ MovesTwoPowerRoot (s g) y ∧ ¬ MovesTwoPowerRoot (s g) (1 - y⁻¹)) ∧
  ∀ (p f : ℕ) (g : W) (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring (TM ℚ 2)) (a b : HE.Cl ℚ),
    p.Prime → 1 ≤ f → Off S u → HE.Fr p g.1 u f → LiesOverResiduePoint 2 u V a → PreservesValuationSubring (s g) V → V.valuation (y - (cM 2 (GenusZeroFrobeniusCriterion.a3 ℚ)) b) < 1 →
      aq (p ^ f) (resOr u b) ^ 2 = aq (p ^ f) (resOr u x) ^ 2

inductive IsSquareRootChain : TM ℚ 2 → Prop
  | t : IsSquareRootChain (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ))
  | a (y : TM ℚ 2) : IsSquareRootChain y → IsSquareRootChain (1 - y)
  | b (y : TM ℚ 2) : IsSquareRootChain y → IsSquareRootChain y⁻¹
  | c (y w : TM ℚ 2) : IsSquareRootChain y → (2 * w - 1) ^ 2 = y → IsSquareRootChain w

def SquareRootChainEmbedding : Prop := ∀ y : TM ℚ 2, IsSquareRootChain y → (∃ io rs, Fin0St.IoP y io rs) ∧
  ∀ (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring (TM ℚ 2)) (a : HE.Cl ℚ),
    u.valuation (2 : HE.Cl ℚ) = 1 → LiesOverResiduePoint 2 u V a →
      ∃ b : HE.Cl ℚ, u.valuation b = 1 ∧ u.valuation (1 - b) = 1 ∧ V.valuation (y - (cM 2 (GenusZeroFrobeniusCriterion.a3 ℚ)) b) < 1

def SectionCurveStatementAt (y : TM ℚ 2) : Prop := ∀ (S : Set (ValuationSubring ℚ)) (W : Subgroup (HE.GK ℚ)) (s : W →* TripodPairGroup ℚ 2),
  S.Finite → ContainsPlacesOverPrime 2 S → IsOpenTwoPowerIndexWithConjugations W → IsSectionInertiaCommuting 2 W S s → SectionFrobeniusCondition₂ S W s → (∀ g, (s g).1.2 y = y) →
  (∃ (g : W) (u : ValuationSubring (HE.Cl ℚ)), IsInertiaElementAt₂ u (s g) ∧ (MovesTwoPowerRoot (s g) y ∨ MovesTwoPowerRoot (s g) (1 - y))) →
    ∃ x, IsCurveOfSectionAlong S W s y x

def SectionCurveStatementAtParameter : Prop := SectionCurveStatementAt (tM 2 (GenusZeroFrobeniusCriterion.a3 ℚ))

def SectionCurveStatementOnChains : Prop := ∀ y, IsSquareRootChain y → SectionCurveStatementAt y

def G1a : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (u : ValuationSubring (HE.Cl ℚ)) (J : Subgroup (HE.GK ℚ)) (A : Type)
  [Group A] [Finite A] (ψ : J →* A) (p f : ℕ) (φ : HE.GK ℚ) (i j : J), IsOpen (W : Set (HE.GK ℚ)) → IsOddPlace u →
  (∀ g, g ∈ J ↔ g ∈ W ∧ HE.InertAt g u) → IsPGroup 2 A → IsOpen (ψ.ker : Set J) → p.Prime → 1 ≤ f → φ ∈ W →
  HE.Fr p φ u f → j.1 = φ * i.1 * φ⁻¹ → ψ j = ψ i ^ p ^ f

def G1b : Prop := ForAllOddPrimePlaces fun p u => ∀ (f : ℕ) (b : Fin 3 → Option (ClosureResidueField u)) (ph : MarkedLineTower 2 b ≃+* MarkedLineTower 2 b) (z : MarkedLineGaloisGroup 2 b),
  1 ≤ f → PtNorm b → FixesLineCoordinate 2 b ph → ActsAsPowOnConstants 2 b (p ^ f) ph → twIsConj ph z (z ^ p ^ f) →
  ∃ (i : Fin 3) (W : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) 2 (ptS b)),
    Over 2 b (b i) W ∧ z ∈ twStab W

def NormalizedTateBasisImplication : Prop := C0 → NormalizedTateBasisExists
def LegendreFirstImplication : Prop := L0 → NormalizedTateBasisExists → L1
def LegendreSecondImplication : Prop := C1 → L0 → L2
def CuspEigenvalueOfCoordinateFunctions : Prop := AuxiliaryStatementTwentyEight → TeichmullerResidueProperties → L0 → LegendreFrobeniusTrace
def LandenIdentityOfTeichmuller : Prop := TeichmullerResidueProperties → LandenTraceIdentity
def LegendreThirdImplication : Prop := TeichmullerResidueProperties → HermiteFrobeniusOpenSubgroup → P0W → P1 → L2 → LegendreFrobeniusTrace → L3
def LegendreFourthImplication : Prop := L0 → L4
def LegendreFifthImplication : Prop := C1 → P0W → P1 → CuspPlaceStabilisers → L2 → L3 → L4 → G2 → L5
def CuspStabiliserFirstImplication : Prop := Q1 → C1 → P0W → P1 → CuspPlaceStabilisers → ExistsSpecialisationIsomorphism → G1a → G1b → G1
def CuspStabiliserSecondImplication : Prop := C1 → P0W → P1 → CuspPlaceStabilisers → G2
def CuspEigenvalueImplication : Prop := P0W → L0 → L2 → L6
def ChainEmbeddingOfStepEmbedding : Prop := StepEmbeddingExistsAllPrimes → SquareRootChainEmbedding
def SectionCurveAtParameterImplication : Prop := TraceWeightNamedInput → LegendreZetaTraceSequence → P1 → L1 → L3 → L4 → L5 → L6 → G1 → G2 → G3 → SectionCurveStatementAtParameter
def SectionCurveOnChainsImplication : Prop := SquareRootChainEmbedding → SectionCurveStatementAtParameter → SectionCurveStatementOnChains

end TwoAdicTraceWeights
end G
end PadicSections
