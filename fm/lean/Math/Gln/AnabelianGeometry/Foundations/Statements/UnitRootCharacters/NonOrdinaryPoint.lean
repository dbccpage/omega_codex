import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.QuadraticMapFibres
import Gln.AnabelianGeometry.Foundations.Statements.Places.Basic
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.EmbeddingLaws

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

open B HR OrderBoundAtPoint RamifiedWittVectors EulerProductAndPowerSums AffineCurveCorrespondences

section
variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
def IsIrreducibleOnOpenSubgroups (X : Cv K) (V : X.G →* G2 l) : Prop := Rp p l X V ∧ IsNormUpToTorsion p l X (dt l V) ∧ ∀ U : Subgroup X.G, IsOpen (U : Set X.G) → ∀ v : Fin 2 → EllAdicAlgClosure l, v ≠ 0 →
  ∃ g ∈ U, g.1 ∈ HE.barPart (K := K) p ⊤ ∧ ∀ c : EllAdicAlgClosure l, (V g).val.mulVec v ≠ c • v
def IsIrreducibleTrivialModEllCube (X : Cv K) (V : X.G →* G2 l) : Prop := IsIrreducibleOnOpenSubgroups p l X V ∧ ∀ g i k, ‖(V g).val i k - (1 : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) i k‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 3
def HasOrdinaryFrobenius (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (X : Cv K) (t : HE.GK K → EllAdicAlgClosure l) : Prop := ∃ w g n, Gd X.F X.S w ∧ g ∈ X.G ∧ HE.Fr p g w n ∧ 𝒪.valuation (t g) = 1
def IsRationalPlaceSetting (X : Cv K) (a : ℕ) (ka : Type) [Field ka] [Algebra ka X.F] (Z : Finset (B.HPlace ka X.F)) : Prop := Nat.card ka = p ^ a ∧ IsFunField ka X.F ∧ (∀ x, x ∈ Z ↔ x.1 ∈ X.S) ∧
  (∀ z ∈ Z, z.deg = 1) ∧ Z.card < p ^ a ∧ (∃ x ∉ Z, x.deg = 1) ∧ l ^ 3 ∣ p ^ a - 1
def TraceValuesAtPlaces (X : Cv K) (a : ℕ) {ka : Type} [Field ka] [Algebra ka X.F] (τ : HE.GK K → EllAdicAlgClosure l) (t : B.HPlace ka X.F → EllAdicAlgClosure l) : Prop := ∀ x w g, x.1 ∉ X.S →
  w.comap (algebraMap X.F (HE.Cl K)) = x.1 → g ∈ X.G → HE.Fr p g w (a * x.deg) → t x = τ g
def IsPrimeToEllPart (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (X : Cv K) (t t' : HE.GK K → EllAdicAlgClosure l) : Prop := ∃ j : ℕ, ∀ w g n, Gd X.F X.S w → g ∈ X.G → HE.Fr p g w n →
  (𝒪.valuation (t g) ≠ 1 → t' g = 0) ∧ (𝒪.valuation (t g) = 1 → (∃ m : ℕ, Nat.Coprime m (p * l) ∧ t' g ^ m = 1) ∧ 𝒪.valuation (t g ^ l ^ j - t' g ^ l ^ j) < 1)
def Kb (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (X : Cv K) (a : ℕ) (t : HE.GK K → EllAdicAlgClosure l) (α : HE.Cl K) : Prop := ∃ t', IsPrimeToEllPart p l 𝒪 X t t' ∧ IsUnitRootKummerElement p l 𝒪 r₀ X a t' α
def IsIdelicUnitRootCharacter (E : Polynomial ℤ) (em : EllAdicAlgClosure l → RamifiedWittVector p E (kF (K := K) p)) (X : Cv K) (a : ℕ) {ka : Type} [Field ka] [Algebra ka X.F] (Z : Finset (B.HPlace ka X.F)) (τ : HE.GK K → EllAdicAlgClosure l)
    (U : Ide ka X.F →* (RamifiedWittVector p E (kF (K := K) p))ˣ) : Prop := ∃ t α, TraceValuesAtPlaces p l X a τ t ∧ IsHeckePolynomialUnitRoot Z (fun x => em (t x)) α ∧ IsIdeleClassCharacterWithValues (pw p E _) Z α U ∧ ∀ u, fr p E _ a (U u : RamifiedWittVector p E (kF (K := K) p)) = U u
end
def ConstantExtensionSettingExists : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X : Cv K) a, X.IsAdmissibleCurve p a → (∃ a₀ ≥ 1, ∀ a' X', a₀ ∣ a' → IsConstantFieldExtension₃ p X a' X' → ∃ (ka : Type) (_ : Field ka) (_ : Algebra ka X'.F), ∃ Z, IsRationalPlaceSetting p l X' a' ka Z) ∧
  ∀ (ka : Type) [Field ka] [Algebra ka X.F] Z V, IsRationalPlaceSetting p l X a ka Z → IsIrreducibleTrivialModEllCube p l X V → ∃ t, TraceValuesAtPlaces p l X a (tr l V) t ∧ IsNondegenerateTraceFamily p Z t
def Cov3 : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X : Cv K) a s (V : Fin s → (X.G →* G2 l)), X.IsAdmissibleCurve p a → (∀ i, IsIrreducibleOnOpenSubgroups p l X (V i)) → ∃ (Z : Cv K) (a' j : ℕ) (h : Z.G ≤ X.G), Z.IsAdmissibleCurve p a' ∧ X.F ≤ Z.F ∧
  (∀ w, Gd Z.F Z.S w ↔ Gd X.F X.S w) ∧ GeometricProLKernelSet p l Z = GeometricProLKernelSet p l X ∧ (∀ g ∈ X.G, ∀ u ∈ Z.G, g * u * g⁻¹ ∈ Z.G) ∧ (∀ y ∈ Z.F, IsSeparable X.F y) ∧ (GeometricGaloisSubgroup₃ p Z).relIndex (GeometricGaloisSubgroup₃ p X) = l ^ j ∧
  ∀ i, IsIrreducibleTrivialModEllCube p l Z ((V i).comp (Subgroup.inclusion h))
def EisensteinEmbeddingExists : Prop := ForallTeichmullerPlaceData fun p l _ _ _ _ _ 𝒪 r₀ _ => ∀ Fd : Subfield (EllAdicAlgClosure l), FiniteDimensional ℚ Fd → ∃ E a₁ em, Eis p E ∧ 1 ≤ a₁ ∧ IsEmbeddingOverResidueMap p l E a₁ 𝒪 r₀ Fd em
def AbN : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 _ _ => ∀ (X : Cv K) a V, X.IsAdmissibleCurve p a → IsIrreducibleTrivialModEllCube p l X V → ∃ a₀ ≥ 1, ∃ Fd : Subfield (EllAdicAlgClosure l), FiniteDimensional ℚ Fd ∧
  ∀ w g n, Gd X.F X.S w → g ∈ X.G → HE.Fr p g w (a₀ * n) → tr l V g ∈ 𝒪 ∧ tr l V g ∈ Fd ∧ dt l V g = (p : EllAdicAlgClosure l) ^ (a₀ * n)
def IntX : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 _ _ => ∀ (X : Cv K) a V, X.IsAdmissibleCurve p a → IsIrreducibleOnOpenSubgroups p l X V → ∀ w g n, Gd X.F X.S w → g ∈ X.G → HE.Fr p g w n → tr l V g ∈ 𝒪 ∧
  ∀ g' n', g' ∈ X.G → HE.Fr p g' w n' → 𝒪.valuation (tr l V g) = 1 → 𝒪.valuation (tr l V g') = 1
def V1N : Prop := ForAllCharacterPlaceData fun _ O _ π ka K _ _ _ ψ Z => ∀ (l : ℕ) [Fact l.Prime] (d : AD l ka K) (R : Subring (EllAdicAlgClosure l)) (e : R →+* O) (t : B.HPlace ka K → R) (ψ₀ : AddChar ka R),
  OkZ d Z (fun x => t x) → PhFin d → (∀ c, (ψ₀ c : EllAdicAlgClosure l) = d.ψ c ∧ e (ψ₀ c) = ψ c) → V1 π ψ (divisorCoeffOffPlaces Z fun x => e (t x))
def KuN : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ _ => ∀ (X : Cv K) a V, X.IsAdmissibleCurve p a → IsIrreducibleTrivialModEllCube p l X V → HasOrdinaryFrobenius p l 𝒪 X (tr l V) → ∃ a₀ ≥ 1, ∃ α, IsUnitRootKummerElement p l 𝒪 r₀ X a₀ (tr l V) α
def KbX : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ _ => ∀ (X : Cv K) a V, X.IsAdmissibleCurve p a → IsIrreducibleOnOpenSubgroups p l X V → HasOrdinaryFrobenius p l 𝒪 X (tr l V) → ∃ a₀ α, Kb p l 𝒪 r₀ X a₀ (tr l V) α
def CbN : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ _ => ∀ (X₀ : Cv K) a₀, X₀.IsAdmissibleCurve p a₀ → ∃ c₀ : ℕ, ∀ (X : Cv K) a V a' α, X.IsAdmissibleCurve p a → X₀.F ≤ X.F → (∀ y ∈ X.F, IsSeparable X₀.F y) →
  (∀ w, Gd X.F X.S w ↔ Gd X₀.F X₀.S w) → GeometricProLKernelSet p l X₀ ⊆ (X.G : Set (HE.GK K)) → IsIrreducibleTrivialModEllCube p l X V → IsUnitRootKummerElement p l 𝒪 r₀ X a' (tr l V) α → ∀ (i : ℕ) T o, IsOrdersAtGoodPlaces p X (α ^ (p ^ a' - 1))⁻¹ T o →
    ∑ w ∈ T, Int.fract ((p : ℚ) ^ i * (o w : ℚ) / ((p : ℚ) ^ a' - 1)) ≤ c₀ * (GeometricGaloisSubgroup₃ p X).relIndex (GeometricGaloisSubgroup₃ p X₀)
def FzN : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 _ θ => ∀ (X : Cv K) a s (V : Fin s → (X.G →* G2 l)) (F₁ : IntermediateField K (HE.Cl K)), X.IsAdmissibleCurve p a → FiniteDimensional K F₁ →
  (∀ i, IsIrreducibleOnOpenSubgroups p l X (V i) ∧ HasOrdinaryFrobenius p l 𝒪 X (tr l (V i))) → ∃ a₀ ≥ 1, ∀ a' ≥ 1, a₀ ∣ a' → ∃ Z : Cv K, Z.IsAdmissibleCurve p a' ∧ X.F ⊔ F₁ ≤ Z.F ∧ (∀ w, Gd Z.F Z.S w → Gd X.F X.S w) ∧
    ∀ κ : Fin s → ℕ, (∀ i, 1 ≤ κ i) → ∃ i₁ n₀ : ℕ, ∀ n ≥ n₀, ∀ Λ, IsTwistedLSeries p l θ Z a' (fun i => tr l (V i)) (fun i => dt l (V i)) 1 (fun i => κ i * p ^ n) Λ → HasScaledIntegralCoefficients p l 𝒪 a' i₁ Λ
def ForAllRepresentationPairs (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (_ : 𝒪 →+* kF (K := K) p) (_ : kF (K := K) p →*₀ EllAdicAlgClosure l) (X : Cv K) (_ : ℕ)
    (_ : Fin 2 → (X.G →* G2 l)) (E : Polynomial ℤ) (_ : Subfield (EllAdicAlgClosure l)) (_ : EllAdicAlgClosure l → RamifiedWittVector p E (kF (K := K) p)) (ka : Type) [Field ka] [Algebra ka X.F] (_ : Finset (B.HPlace ka X.F)), Prop) : Prop :=
  ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ θ => ∀ (X : Cv K) a a₁ (V : Fin 2 → (X.G →* G2 l)) E Fd em (ka : Type) [Field ka] [Algebra ka X.F] Z, X.IsAdmissibleCurve p a → (∀ i, IsIrreducibleTrivialModEllCube p l X (V i)) → Eis p E →
    IsEmbeddingOverResidueMap p l E a₁ 𝒪 r₀ Fd em → a₁ ∣ a → (∀ z : EllAdicAlgClosure l, z ^ p = 1 → z ∈ Fd) → IsOpenKernelTowerCharacter p l 𝒪 θ X Fd V 1 → (letI : Algebra ka (od p l 𝒪 X fun i => tr l (V i)).F := (‹Algebra ka X.F› : Algebra ka X.F); IsRationalPlaceSetting p l (od p l 𝒪 X fun i => tr l (V i)) a ka Z) → P p l K 𝒪 r₀ θ X a V E Fd em ka Z
def UnitRootCharacterExists : Prop := ForAllRepresentationPairs fun p l _ _ _ _ _ _ _ _ X a V E _ em _ _ _ Z => ∀ i, ∃ U, IsIdelicUnitRootCharacter p l E em X a Z (tr l (V i)) U
def H7h : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], IsFunField ka K → ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O] (pi : B.HPlace ka K → Kˣ) f
  (ω : Ide ka K →* Oˣ) (T₀ : O) (N : ℕ), (∀ V, IsUnif V (pi V : K)) → PrD f ω → f ≠ 0 → 1 ≤ N → T₀ ^ N = 1 →
  ∃ P : Polynomial O, (∀ n : ℕ, P.coeff n = cf pi (fun _ => (1 : O)) ω f.support n) ∧ P.eval T₀ ≠ 0
def NonOrdinaryPointStatement : Prop := ForAllRepresentationPairs fun p l _ _ K _ _ 𝒪 _ θ X a V E Fd em ka _ _ Z => ∀ (Y : Cv K) C (e : ℕ) (ρ : Fin 2 → (Y.G →* G2 l)) τX τY (U : Fin 2 → (Ide ka X.F →* (RamifiedWittVector p E (kF (K := K) p))ˣ)), Y.IsAdmissibleCurve p a →
  Cor p l X Y C → IsOpenKernelTowerCharacter p l 𝒪 θ X Fd V τX → IsOpenKernelTowerCharacter p l 𝒪 θ Y Fd ρ τY → (∀ (g : X.G) (g' : Y.G), (g.1, g'.1) ∈ C → τX g = τY g' ∧ ∀ i, V i g = ρ i g') →
  (od p l 𝒪 Y fun i => tr l (ρ i)).S.Finite → (∀ i, IsIdelicUnitRootCharacter p l E em X a Z (tr l (V i)) (U i)) → (∀ g, τX g ^ l ^ e = 1) →
  (∀ w, w ≠ ⊤ → ¬ Gd X.F X.S w → ∃ i : X.G, HE.InertAt i.1 w ∧ τX i ≠ 1) → (∃ w g, Gd Y.F Y.S w ∧ g ∈ Y.G ∧ HE.Fr p g w a ∧ 𝒪.valuation (tr l (ρ 0) g) < 1) →
  (∀ w g n, Gd Y.F Y.S w → g ∈ Y.G → HE.Fr p g w n → 𝒪.valuation (tr l (ρ 0) g) = 1 → fr p E _ 1 (em (tr l (ρ 0) g)) = em (tr l (ρ 1) g) ∧ fr p E _ 1 (em (dt l (ρ 0) g)) = em (dt l (ρ 1) g)) →
  ∃ z ∈ Z, z.1 ∉ X.S ∧ ∃ N ≥ 1, ∀ u, IsLocU z u → fr p E _ 1 (U 0 u : RamifiedWittVector p E (kF (K := K) p)) ^ N = (U 1 u : RamifiedWittVector p E (kF (K := K) p)) ^ N
def LcN : Prop := ForAllRepresentationPairs fun p l _ _ K _ _ 𝒪 r₀ _ X a V E _ em ka _ _ Z => ∀ (U : Fin 2 → (Ide ka X.F →* (RamifiedWittVector p E (kF (K := K) p))ˣ)) z (N a' : ℕ) α₁ α₂, (∀ i, IsIdelicUnitRootCharacter p l E em X a Z (tr l (V i)) (U i)) →
  z ∈ Z → z.1 ∉ X.S → 1 ≤ N → (∀ u, IsLocU z u → fr p E _ 1 (U 0 u : RamifiedWittVector p E (kF (K := K) p)) ^ N = (U 1 u : RamifiedWittVector p E (kF (K := K) p)) ^ N) → IsUnitRootKummerElement p l 𝒪 r₀ X a' (tr l (V 0)) α₁ → IsUnitRootKummerElement p l 𝒪 r₀ X a' (tr l (V 1)) α₂ →
  (α₁ ^ p / α₂) ^ 2 ∈ ConstantFieldCompositum₄ p X
def UnitRootAgreementAtNonOrdinary : Prop := ForAllCharacterPlaceData fun p O _ π ka K _ _ _ _ Z => ∀ (l : ℕ) [Fact l.Prime] (S : Finset (B.HPlace ka K)) (R : Subring (EllAdicAlgClosure l)) (e : Fin 2 → (R →+* O)) (t : Fin 2 → B.HPlace ka K → R) (α : Fin 2 → B.HPlace ka K → Oˣ)
  (U : Fin 2 → (Ide ka K →* Oˣ)) (z : B.HPlace ka K) (N : ℕ), l ≠ p → S ⊆ Z → 3 ≤ S.card → (∀ x ∈ Z, x.deg = 1) →
  (∀ i, Function.Injective (e i) ∧ IsNondegenerateTraceFamily p S (fun x => (t i x : EllAdicAlgClosure l)) ∧ IsHeckePolynomialUnitRoot Z (fun x => e i (t i x)) (α i) ∧ IsIdeleClassCharacterWithValues π Z (α i) (U i)) → z ∈ Z → z ∉ S → ¬ IsUnit (e 0 (t 0 z)) → 1 ≤ N →
  (∀ u, IsLocU z u → U 0 u ^ N = U 1 u ^ N) → ∃ c : O, ∀ x ∉ Z, π ∣ ((α 0 x / α 1 x : Oˣ) : O) ^ 2 - c ^ x.deg
def AbNOf : Prop := ConstantExtensionSettingExists → Aut → WhittakerDataAutomorphyProperty → AbN
def IntXOf : Prop := Cov3 → AbN → IntX
def NonOrdinaryFirstImplication : Prop := ConstantExtensionSettingExists → Aut → AbN → EisensteinEmbeddingExists → V1N → NonOrdinaryPlacesFinite → CBh → BId → HeckeCharacterHasGaloisCharacter → H9 → KuN
def NonOrdinarySecondImplication : Prop := Cov3 → IntX → KuN → KbX
def NonOrdinaryThirdImplication : Prop := ConstantExtensionSettingExists → Aut → AbN → CBh → KummerElementPairStatement → ArtinSchreierConstantExists → HeckeReciprocalRoots → CbN
def FzNOf : Prop := Cov3 → ConstantExtensionSettingExists → Aut → AbN → EisensteinEmbeddingExists → V1N → NonOrdinaryPlacesFinite → CoeffConditionMonotoneInPlaces → CoeffConditionPassesToUnitRoot → SMh → OrdinaryEulerProductStatement → EmL → FzN
def UnitRootCharacterExistsOf : Prop := ConstantExtensionSettingExists → Aut → V1N → CoeffConditionMonotoneInPlaces → CoeffConditionPassesToUnitRoot → UnitRootProductCongruence → UnitRootCharacterExtension → EmL → UnitRootCharacterExists
def HeckeEquationGaussSumImplication : Prop := HeckeFunctionalEquation → GaussSumProductFormula → H7h
def NonOrdinaryPointImplication : Prop := DK → PowersToFiniteLevelCharacters → EulerProductAndPowerSums.H4 → BId → GaloisCharacterReciprocity → HeckeCharacterHasGaloisCharacter → H7h → NonOrdinaryPointStatement
def LcNOf : Prop := ConstantExtensionSettingExists → EmL → UnitRootAgreementAtNonOrdinary → LcN

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
