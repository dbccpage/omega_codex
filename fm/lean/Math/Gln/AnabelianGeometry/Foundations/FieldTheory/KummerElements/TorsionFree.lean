import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.LocalCharacters
import Gln.AnabelianGeometry.Foundations.Statements.Places.Basic
import Gln.AnabelianGeometry.Foundations.Statements.Tripod.Determinant
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.EmbeddingLaws
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerElements.SquareFixed

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots

def TorsionFreeOnPPowerSubgroup : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (E : Polynomial ℤ) (a : ℕ) (H : Subgroup (HE.GK K)) (θ : H →* (RamifiedWittVector p E (kF (K := K) p))ˣ), Eis p E → 1 ≤ a → IsOpen (H : Set (HE.GK K)) →
  (∀ n : ℕ, IsOpen {g : H | pw p E (kF (K := K) p) ^ n ∣ (θ g : RamifiedWittVector p E (kF (K := K) p)) - 1}) → (∀ g, fr p E (kF (K := K) p) a (θ g : RamifiedWittVector p E (kF (K := K) p)) = θ g) →
  ∃ (U : Subgroup (HE.GK K)) (k : ℕ), IsOpen (U : Set (HE.GK K)) ∧ U ≤ H ∧ (∀ g ∈ H, g ^ p ^ k ∈ U) ∧ ∀ g : H, g.1 ∈ U → IsOfFinOrder (θ g) → θ g ^ (p ^ a - 1) = 1
def FrameAtPlaceOfCover : Prop := ForallWittCurveData fun p l _ _ K _ _ 𝒪 r₀ E em X _ _ t d => ∀ (Z : Cv K) (w : ValuationSubring (HE.Cl K)), FiniteDimensional K Z.F → Z.S.Finite → X.F ≤ Z.F →
  (∀ w', Gd Z.F Z.S w' → Gd X.F X.S w') → Gd Z.F Z.S w → ∃ (a₀ : ℕ) (y : HE.Cl K) (T : Set (ValuationSubring Z.F)), 1 ≤ a₀ ∧ T.Finite ∧ Z.S ⊆ T ∧ ∀ (a : ℕ) (Z' : Cv K), a₀ ∣ a → IsConstantFieldExtension₃ p Z a Z' →
  ∃ (A : FrobeniusPsiRing) (ι : A.Γ →+* RamifiedWittVector p E (HE.Cl K)), IsPBasis₂ p Z'.F.toSubfield y ∧ IsWittFrame p E Z'.F.toSubfield y a A ι ∧ IsIntegralPBasis p Z'.F.toSubfield y w ∧
    IsUniformiserOfSubfield Z'.F.toSubfield w y ∧ ∀ i, ∃ (Φ : A.M) (P : A.Mˣ) (b c : A.Γˣ) (B : A.Γ) (α β : (RamifiedWittVector p E (HE.Cl K))ˣ) (α₀ : HE.Cl K)
      (u v : Z'.G →* (RamifiedWittVector p E (kF (K := K) p))ˣ), OrderBoundAtPoint.IsTriangularForm A Φ P b c B ∧ IsIntegralFrobeniusMatrix (DigitsInValuationSubring p E ι w) Φ (∃ g ∈ X.G, ∃ n, HE.Fr p g w n ∧ 𝒪.valuation (t i g) ≠ 1) ∧
      fr p E (HE.Cl K) a α * ι b = α ∧ fr p E (HE.Cl K) a β * ι c = β ∧ pw p E (HE.Cl K) ∣ (α : RamifiedWittVector p E (HE.Cl K)) - tc p E α₀ ∧ IsUnitRootKummerElement p l 𝒪 r₀ ⟨Z.F, T⟩ a (t i) α₀ ∧ ∀ g : Z'.G,
        fr p E (kF (K := K) p) a (u g : RamifiedWittVector p E (kF (K := K) p)) = u g ∧
        wm p E (kF (K := K) p).subtype (u g) * WittDigitGaloisAction p E g.1 α = α ∧ wm p E (kF (K := K) p).subtype (v g) * WittDigitGaloisAction p E g.1 β = β ∧ ∀ w' (n : ℕ), HE.Fr p g.1 w' n →
          (Gd Z.F T w' ∨ w'.comap (algebraMap Z.F (HE.Cl K)) = w.comap (algebraMap Z.F (HE.Cl K)) ∧ 𝒪.valuation (t i g.1) = 1) →
          𝒪.valuation (t i g.1) = 1 ∧ em (t i g.1) = u g + (p : RamifiedWittVector p E (kF (K := K) p)) ^ n * v g ∧ em (d i g.1) = (p : RamifiedWittVector p E (kF (K := K) p)) ^ n * u g * v g
def LocalStepOnDigits : Prop := ForallWittFrameAtPlace fun p _ K _ _ E a F y A ι w => IsUniformiserOfSubfield F.toSubfield w y → (∃ g ∈ F.fixingSubgroup, HE.Fr p g w a) → ∀ (Φ : Fin 2 → A.M) (P : Fin 2 → A.Mˣ) (b c : Fin 2 → A.Γˣ)
  (B : Fin 2 → A.Γ) (no : Fin 2 → Prop) (α β : Fin 2 → (RamifiedWittVector p E (HE.Cl K))ˣ) (α₀ : Fin 2 → HE.Cl K) (m : ℕ), (∀ i, OrderBoundAtPoint.IsTriangularForm A (Φ i) (P i) (b i) (c i) (B i) ∧ IsIntegralFrobeniusMatrix (DigitsInValuationSubring p E ι w) (Φ i) (no i) ∧
    fr p E (HE.Cl K) a (α i) * ι (b i) = α i ∧ fr p E (HE.Cl K) a (β i) * ι (c i) = β i ∧ pw p E (HE.Cl K) ∣ (α i : RamifiedWittVector p E (HE.Cl K)) - tc p E (α₀ i)) → (no 0 ∨ no 1) → ¬ p ∣ m →
  (∀ g ∈ F.fixingSubgroup, WittDigitGaloisAction p E g (fr p E (HE.Cl K) 1 (α 0 * β 0)) * (α 1 * β 1) = fr p E (HE.Cl K) 1 (α 0 * β 0) * WittDigitGaloisAction p E g (α 1 * β 1) ∧ (HE.InertAt g w →
    (WittDigitGaloisAction p E g (fr p E (HE.Cl K) 1 (α 0)) * α 1) ^ m = (fr p E (HE.Cl K) 1 (α 0) * WittDigitGaloisAction p E g (α 1)) ^ m)) →
  ∀ g ∈ HE.barPart (K := K) p F.fixingSubgroup, g ((α₀ 0 ^ p / α₀ 1) ^ 2) = (α₀ 0 ^ p / α₀ 1) ^ 2
def KummerTorsionFreeReductionOne : Prop := W1 → W4 → EulerProductAndPowerSums.H4 → TorsionFreeOnPPowerSubgroup
def KummerTorsionFreeReductionTwo : Prop := W1 → W2 → WittFrameOverPerfectField → D1 → ExistsLocalCoordinate → MoreConstantsStatement → PlacesBasicProperties → PlacesOverSetAndGoodFrobenius → OrdinaryCriterionOnMatrix → FiniteConstantFieldStatement → EmL → EtQ → FrameAtPlaceOfCover
def KummerTorsionFreeReductionThree : Prop := W1 → W2 → WittFrameOverPerfectField → WittFrameFrobeniusLift → LocalMatrixPairComparison → LocalStepOnDigits
def GeometricPartFixesSquareReduction : Prop := W2 → W4 → FrobeniusElementsExist₃ → MoreConstantsStatement → PlacesBasicProperties → CoversAndCorrespondences → PlacesOverSetAndGoodFrobenius → KummerElementPairStatement → TorsionFreeOnPPowerSubgroup → FrameAtPlaceOfCover → LocalStepOnDigits → GeometricPartFixesSquare
def KummerTorsionFreeFinalReduction : Prop := W1 → W2 → W4 → FrobeniusElementsExist₃ → PlacesOverSetAndGoodFrobenius → FrameAtPlaceOfCover → KummerElementUnitRootCharacter

end AffineCurveCorrespondences
end G
end PadicSections
