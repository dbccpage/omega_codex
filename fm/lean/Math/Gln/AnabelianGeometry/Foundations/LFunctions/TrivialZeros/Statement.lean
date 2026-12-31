import Gln.AnabelianGeometry.Foundations.LFunctions.TrivialZeros.CoordinateModPowers
import Gln.AnabelianGeometry.Foundations.Statements.GraphsOfMaps.TwoRoots
import Gln.AnabelianGeometry.Foundations.Statements.Places.Basic
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceDegrees
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.AbelianStatements

noncomputable section

namespace PadicSections
namespace G
namespace TrivialZeroRoots

open B HR AffineCurveCorrespondences EulerProductAndPowerSums FunctionFieldLFunctionRoots Polynomial Classical

section
variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p] (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l)
abbrev CurveMatrixRep (Y : Cv K) (r : ℕ) : Type := Y.G →* Matrix.GeneralLinearGroup (Fin r) (EllAdicAlgClosure l)
def IsFrobeniusAtGoodPlace (Y : Cv K) (w : ValuationSubring (HE.Cl K)) (g : Y.G) (n : ℕ) : Prop := Gd Y.F Y.S w ∧ HE.Fr p g.1 w n
def rv (w : ValuationSubring (HE.Cl K)) (x : HE.Cl K) : kF (K := K) p := Classical.epsilon fun c : kF (K := K) p => w.valuation (x - (c : HE.Cl K)) < 1
def CoeffsCongruentModElement (π : EllAdicAlgClosure l) (P Q : (EllAdicAlgClosure l)[X]) : Prop := ∀ i, 𝒪.valuation (P.coeff i - Q.coeff i) ≤ 𝒪.valuation π
def HasSingleUnitRoot (Y : Cv K) {r : ℕ} (W : CurveMatrixRep l Y r) (la : ValuationSubring (HE.Cl K) → Y.G → ℕ → kF (K := K) p) : Prop := Rp p l Y W ∧ ∃ π : EllAdicAlgClosure l, 𝒪.valuation π < 1 ∧
  ∀ w g n, IsFrobeniusAtGoodPlace p Y w g n → CoeffsCongruentModElement l 𝒪 π (X * (W g).val.charpoly) (X ^ r * (X - C (θ (la w g n))))
def IsRootIndicatorSet (Y : Cv K) (y : HE.Cl K) (E : Finset (kF (K := K) p)) : Prop := ∃ (r : ℕ) (W : CurveMatrixRep l Y r), HasSingleUnitRoot p l 𝒪 θ Y W fun w _ _ => if rv p w y ∈ E then 0 else 1
def Pre (Y : Cv K) (y : HE.Cl K) (E : Finset (kF (K := K) p)) : Prop := ∃ (r a M : ℕ) (W : CurveMatrixRep l Y r) (π : EllAdicAlgClosure l), Rp p l Y W ∧ 1 ≤ M ∧ 𝒪.valuation π < 1 ∧
  ∀ w g n, IsFrobeniusAtGoodPlace p Y w g n → ∃ a', a' ≤ a ∧ a' ≤ r ∧ (a' < a ↔ rv p w y ∈ E) ∧ CoeffsCongruentModElement l 𝒪 π (W g ^ M).val.charpoly (X ^ (r - a') * (X - 1) ^ a')
def MemRootIndicatorSet (y : HE.Cl K) (z : kF (K := K) p) : Prop := ∃ (a : ℕ) (Y : Cv K) (E : Finset (kF (K := K) p)), Y.IsAdmissibleCurve p a ∧ IsTripodCoordinate p Y a y ∧ z ∈ E ∧ IsRootIndicatorSet p l 𝒪 θ Y y E
def Ker (B : Cv K) {n s : ℕ} (a : Fin n → HE.Cl K) (c : Fin s → HE.Cl K) (e : Fin s → Fin n → ℤ) : Prop := (0 : HE.Cl K) ∈ Set.range a ∧ (1 : HE.Cl K) ∈ Set.range a ∧
  (∀ i i', i ≠ i' → IsSUnitOnCurve B B.S (a i - a i')) ∧ ∀ j, IsSUnitOnCurve B B.S (c j) ∧ e j ≠ 0 ∧ ∃ (c' : HE.Cl K) (e' : Fin n → ℤ), IsSUnitOnCurve B B.S c' ∧
    RatFunc.C (c j) * ∏ i, (RatFunc.X - RatFunc.C (a i)) ^ e j i + RatFunc.C c' * ∏ i, (RatFunc.X - RatFunc.C (a i)) ^ e' i = 1
def vl {n : ℕ} (w : ValuationSubring (HE.Cl K)) (a : Fin n → HE.Cl K) (c : HE.Cl K) (e : Fin n → ℤ) (z : kF (K := K) p) : kF (K := K) p := rv p w c * ∏ i, (z - rv p w (a i)) ^ e i
def IsFiniteUnramifiedCharacter (Y : Cv K) (ω : Y.G →* (kF (K := K) p)ˣ) : Prop := IsOpen (ω.ker : Set Y.G) ∧ ∀ w, Gd Y.F Y.S w → ∀ i : Y.G, HE.InertAt i.1 w → ω i = 1
def Rat1 (Y : Cv K) (a : ℕ) (R : Set (ValuationSubring Y.F)) : Prop := R.Finite ∧ ∀ w, Gd Y.F Y.S w → ¬ Gd Y.F R w → ∃ g ∈ Y.G, HE.Fr p g w a
end
def ForAllValuationCharacterData (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (_ : ValuationSubring (EllAdicAlgClosure l)) (_ : kF (K := K) p →*₀ EllAdicAlgClosure l), Prop) : Prop :=
  ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ 𝒪 r₀ θ, IsPlaceWithTeichmullerSection p l 𝒪 r₀ θ → IsArchimedeanValuation 𝒪 → P p l K 𝒪 θ
def RootProductsCharactersCovers : Prop := ForAllValuationCharacterData fun p l _ _ K _ _ 𝒪 θ => ∀ Y : Cv K, FiniteDimensional K Y.F → (∀ r r' (W : CurveMatrixRep l Y r) (W' : CurveMatrixRep l Y r') la la', HasSingleUnitRoot p l 𝒪 θ Y W la → HasSingleUnitRoot p l 𝒪 θ Y W' la' →
    ∃ V : CurveMatrixRep l Y (r * r'), HasSingleUnitRoot p l 𝒪 θ Y V (la * la') ∧ ∀ g, (V g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) (W g).val (W' g).val)) ∧
  ∀ ω : Y.G →* (kF (K := K) p)ˣ, IsOpen (ω.ker : Set Y.G) → (∀ g : Y.G, g.1 ∈ GeometricProLKernelSet p l Y → ω g = 1) → ∃ V : CurveMatrixRep l Y 1, HasSingleUnitRoot p l 𝒪 θ Y V (fun _ g _ => ω g) ∧ ∀ g, (V g).val 0 0 = θ (ω g)
def Top : Prop := ForAllValuationCharacterData fun p l _ _ K _ _ 𝒪 θ => ∀ (Y : Cv K) y E, FiniteDimensional K Y.F → Pre p l 𝒪 Y y E → IsRootIndicatorSet p l 𝒪 θ Y y E
def Ind : Prop := ForAllValuationCharacterData fun p l _ _ K _ _ 𝒪 θ => ∀ (Y Y' : Cv K) (a b : ℕ) (s : HE.Cl K) E, Y.IsAdmissibleCurve p a → IsTripodCoordinate p Y a (s ^ l ^ b) → l ^ b ∣ p ^ a - 1 → IsTowerLayer₃ p l Y Y' a →
  Y'.F.toSubfield = SubfieldWithFiniteConstants p {s} a → IsRootIndicatorSet p l 𝒪 θ Y' s E → Pre p l 𝒪 Y (s ^ l ^ b) (E.image (· ^ l ^ b))
def RootPushforward : Prop := ForAllValuationCharacterData fun p l _ _ K _ _ 𝒪 _ => ∀ (Y B : Cv K) (a₀ a₁ n s : ℕ) y (a : Fin n → HE.Cl K) (c : Fin s → HE.Cl K) e (r : Fin s → ℕ) (G : ∀ j, CurveMatrixRep l Y (r j)) (t : Fin s → ℕ → kF (K := K) p → EllAdicAlgClosure l),
  Y.IsAdmissibleCurve p a₀ → IsTripodCoordinate p Y a₀ y → B.IsAdmissibleCurve p a₁ → a₀ ∣ a₁ → Ker B a c e → (∀ j, Rp p l Y (G j) ∧ ∀ w g m, IsFrobeniusAtGoodPlace p Y w g m → (G j g).val.trace = t j m (rv p w y) ∧ ∀ i, (G j g).val.charpoly.coeff i ∈ 𝒪) →
  ∃ (r' : ℕ) (W : CurveMatrixRep l B r'), Rp p l B W ∧ ∀ w g m, IsFrobeniusAtGoodPlace p B w g m → ∃ ε : Multiset (EllAdicAlgClosure l), (∀ x ∈ ε, x ∈ 𝒪) ∧ ∀ k, 1 ≤ k → (W g ^ k).val.trace =
    (p : EllAdicAlgClosure l) ^ (m * k) * pS ε k - ∑ᶠ z ∈ {z : kF (K := K) p | z ^ p ^ (m * k) = z ∧ ∀ i, z ≠ rv p w (a i)}, ∏ j, t j (m * k) (vl p w a (c j) (e j) z)
def PuK : Prop := ForAllValuationCharacterData fun p l _ _ K _ _ 𝒪 θ => ∀ (Y B : Cv K) (a₀ a₁ n s A : ℕ) y u (a : Fin n → HE.Cl K) (c : Fin s → HE.Cl K) e E E', Y.IsAdmissibleCurve p a₀ → IsTripodCoordinate p Y a₀ y → B.IsAdmissibleCurve p a₁ → a₀ ∣ a₁ →
  Ker B a c e → IsRootIndicatorSet p l 𝒪 θ Y y E → (∀ w, Gd B.F B.S w → ∃ R : Finset (kF (K := K) p), (∀ z, z ∈ R ↔ (∃ i, z = rv p w (a i)) ∨ ∃ j, vl p w a (c j) (e j) z ∈ E) ∧ R.card ≤ A ∧
    (R.card < A ↔ rv p w u ∈ E')) → Pre p l 𝒪 B u E'
def CommonCurveForTwoPoints : Prop := ForAllValuationCharacterData fun p l _ _ K _ _ 𝒪 θ => ∀ y z z', MemRootIndicatorSet p l 𝒪 θ y z → MemRootIndicatorSet p l 𝒪 θ y z' → z ≠ 0 → z ≠ 1 → z' ≠ 0 → z' ≠ 1 → ∃ (a₀ : ℕ) (E : Finset (kF (K := K) p)), 1 ≤ a₀ ∧ z ∈ E ∧ z' ∈ E ∧ 0 ∉ E ∧ 1 ∉ E ∧
  ∀ a, 1 ≤ a → a₀ ∣ a → ∃ Y : Cv K, Y.IsAdmissibleCurve p a ∧ IsTripodCoordinate p Y a y ∧ IsRootIndicatorSet p l 𝒪 θ Y y E
def RootIndicatorSetNontrivialPoint : Prop := ForAllValuationCharacterData fun p l _ _ K _ _ 𝒪 θ => ∀ (Y : Cv K) a y, Y.IsAdmissibleCurve p a → IsTripodCoordinate p Y a y → ∃ z, z ≠ 0 ∧ z ≠ 1 ∧ MemRootIndicatorSet p l 𝒪 θ y z
def IndicatorClosedOneSubMul : Prop := ForAllValuationCharacterData fun p l _ _ _ _ _ 𝒪 θ => ∀ y z z', MemRootIndicatorSet p l 𝒪 θ y z → MemRootIndicatorSet p l 𝒪 θ y z' → MemRootIndicatorSet p l 𝒪 θ y (1 - z) ∧ MemRootIndicatorSet p l 𝒪 θ y (z * z')
def IndicatorClosureRelation : Prop := ForAllValuationCharacterData fun p l _ _ _ _ _ 𝒪 θ => ∀ y z z' r (b : ℕ), 1 ≤ b → MemRootIndicatorSet p l 𝒪 θ y z → MemRootIndicatorSet p l 𝒪 θ y z' → z ≠ 0 → z ≠ 1 → (1 + z * (r - 1)) ^ l ^ b - 1 = z' * (r ^ l ^ b - 1) →
  MemRootIndicatorSet p l 𝒪 θ y (r ^ l ^ b)
def All : Prop := ForAllValuationCharacterData fun p l _ _ K _ _ 𝒪 θ => ∀ (Y : Cv K) a y z, Y.IsAdmissibleCurve p a → IsTripodCoordinate p Y a y → MemRootIndicatorSet p l 𝒪 θ y z
def TameCharactersAsRoots : Prop := ForAllValuationCharacterData fun p l _ _ K _ _ 𝒪 θ => ∃ Z : Finset (kF (K := K) p), ∀ m n₀, IsAdmissibleModulus l p m n₀ → ∃ n₁, ∀ (Y : Cv K) a y (κ : ℕ), Y.IsAdmissibleCurve p a → IsNonconstantExceptionalUnit p Y y → l ^ n₁ ∣ p ^ a - 1 →
  m ∣ p ^ a - 1 ∧ ∃ Z' ⊆ Z, ∃ (r : ℕ) (W : CurveMatrixRep l Y r), HasSingleUnitRoot p l 𝒪 θ Y W fun w _ n => if rv p w y ∈ Z' then 0 else rv p w y ^ (κ * ((p ^ n - 1) / m))
def LR : Prop := ForAllValuationCharacterData fun p l _ _ K _ _ _ θ => ∀ (Y : Cv K) a dg g ω, Y.IsAdmissibleCurve p a → AreDegreesAndFrobeniusElements p Y a dg g → IsFiniteUnramifiedCharacter p Y ω → ∃ (P : (EllAdicAlgClosure l)[X]) (ε : kF (K := K) p),
  EulerProductSeries dg (fun v => θ (ω (g v))) * (1 - PowerSeries.C ((p : EllAdicAlgClosure l) ^ a * θ ε) * PowerSeries.X) = (P : PowerSeries (EllAdicAlgClosure l))
def TrivialZerosMatch : Prop := ForAllValuationCharacterData fun p l _ _ K _ _ 𝒪 θ => ∀ (X Y : Cv K) a C r (V : CurveMatrixRep l X r) (W : CurveMatrixRep l Y r) ωX ωY RX RY, X.IsAdmissibleCurve p a → Y.IsAdmissibleCurve p a → Cor p l X Y C →
  (∀ (g : X.G) (g' : Y.G), (g.1, g'.1) ∈ C → V g = W g') → IsFiniteUnramifiedCharacter p X ωX → IsFiniteUnramifiedCharacter p Y ωY → (∀ w, w ≠ ⊤ → ¬ Gd X.F X.S w → ∃ i : X.G, HE.InertAt i.1 w ∧ ωX i ≠ 1) → Rat1 p X a RX → Rat1 p Y a RY →
  HasSingleUnitRoot p l 𝒪 θ X V (fun w g _ => if Gd X.F RX w then (ωX g : kF (K := K) p) else 0) → HasSingleUnitRoot p l 𝒪 θ Y W (fun w g _ => if Gd Y.F RY w then (ωY g : kF (K := K) p) else 0) →
  ∀ w' g', IsFrobeniusAtGoodPlace p Y w' g' a → ¬ Gd Y.F RY w' → ∃ w g, IsFrobeniusAtGoodPlace p X w g a ∧ ¬ Gd X.F RX w ∧ ωX g = ωY g'
def TopOf : Prop := ExteriorPowerPolynomialMatrix → RootProductsCharactersCovers → Top
def IndOf : Prop := PlacesBasicProperties → CoversAndCorrespondences → Ind
def TrivialZeroFirstImplication : Prop := EulerProductLogDerivative → LogDerivativeLaws → PlacesBasicProperties → RootPushforward → PuK
def CommonCurveForTwoPointsOfParts : Prop := MoreConstantsStatement → CoversAndCorrespondences → RootProductsCharactersCovers → CommonCurveForTwoPoints
def StOf : Prop := EulerProductLogDerivative → LogDerivativeLaws → Kb → StP → MoreConstantsStatement → TaK → DCv → RootProductsCharactersCovers → RootPushforward → Top → Ind → RootIndicatorSetNontrivialPoint
def MuOf : Prop := RootProductsCharactersCovers → CommonCurveForTwoPoints → PuK → Top → IndicatorClosedOneSubMul
def GrOf : Prop := RootProductsCharactersCovers → TaK → CommonCurveForTwoPoints → DCv → PuK → Top → Ind → IndicatorClosureRelation
def AllOf : Prop := RootProductsCharactersCovers → Fld → RootIndicatorSetNontrivialPoint → IndicatorClosedOneSubMul → IndicatorClosureRelation → All
def TameCharactersAsRootsOfParts : Prop := R1 → BinomialPolynomialDegrees → TripodFamilyFiniteFieldLemma → AffineCurveCorrespondences.CharacterExponentPairLemma → CoordinateProductModPowers → RootProductsCharactersCovers → TameCharactersAsRoots
def CurveTraceFormulaImplication : Prop := CurveTraceFormula.Stmt → GeometricFunctionFieldTowerExists → CoversAndCorrespondences → EulerProductLogDerivative → LogDerivativeLaws → LR
def TrivialZeroFinalImplication : Prop := DivisibilityAlongTwoMaps → H7 → FrobeniusElementsExist₃ → EulerProductLogDerivative → LogDerivativeLaws → Lim → LR → RootProductsCharactersCovers → TrivialZerosMatch

end TrivialZeroRoots
end G
end PadicSections
