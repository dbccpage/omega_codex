import Gln.AnabelianGeometry.Foundations.Statements.Cusps.Coinvariants
import Gln.AnabelianGeometry.Foundations.Statements.Places.Basic
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TripodFamily.Restriction
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.CommonFrobenius
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.AbelianStatements

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
abbrev ExponentPolynomialValue (a N x₁ x₂ : ℕ) (z : kF (K := K) p) : kF (K := K) p := (DigitBinomialProduct p a ((p ^ a - 1) / N * x₁) ((p ^ a - 1) / N * x₂)).eval₂ (ZMod.castHom (dvd_refl p) _) z
def DigitRotation : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ a b x₁ x₂, 1 ≤ a → l ^ b ∣ p ^ a - 1 → IsHighExponentPair p l (l ^ b) x₁ x₂ → IsHighExponentPair p l (l ^ b) (p * x₁ % l ^ b) (p * x₂ % l ^ b) ∧
  (∀ z : kF (K := K) p, ExponentPolynomialValue p a (l ^ b) x₁ x₂ z = 0 ↔ ExponentPolynomialValue p a (l ^ b) (p * x₁ % l ^ b) (p * x₂ % l ^ b) z = 0) ∧ ExponentPolynomialValue (K := K) p a (l ^ b) x₁ x₂ 1 = 1 ∧
  ((∀ z : kF (K := K) p, ExponentPolynomialValue p a (l ^ b) x₁ x₂ z = 0 → z = 0) → ∃ e, DigitBinomialProduct p a ((p ^ a - 1) / l ^ b * x₁) ((p ^ a - 1) / l ^ b * x₂) = Polynomial.X ^ e)
def TraceModP : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 _ θ => ∀ (Y : Cv K) a b x₁ x₂ y ρ w g n (y₀ : kF (K := K) p), Y.IsAdmissibleCurve p a → y ∈ Y.F → l ^ b ∣ p ^ a - 1 → 0 < x₁ → x₁ < l ^ b → 0 < x₂ →
  x₂ < l ^ b → Rx p l Y y θ (l ^ b) x₁ x₂ ρ → Gd Y.F Y.S w → g ∈ Y.G → HE.Fr p g w n → w.valuation (y - (y₀ : HE.Cl K)) < 1 → tr l ρ g ∈ 𝒪 ∧
    tr l ρ g ∈ Subring.closure {z : EllAdicAlgClosure l | z ^ l ^ b = 1} ∧ (𝒪.valuation (tr l ρ g) < 1 ↔ ExponentPolynomialValue p a (l ^ b) x₁ x₂ y₀ = 0)
def RpF : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y Z : Cv K) (ρ : Y.G →* G2 l) (h : Z.G ≤ Y.G), FiniteDimensional K Z.F → Rp p l Y ρ →
  (∀ w, Gd Z.F Z.S w → ∀ i : Y.G, i.1 ∈ Z.G → HE.InertAt i.1 w → ρ i = 1) → Rp p l Z (ρ.comp (Subgroup.inclusion h))
def CuspInertiaElementExists : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) a w, Y.IsAdmissibleCurve p a → w ≠ ⊤ → ¬ Gd Y.F Y.S w → ∃ i ∈ Y.G, HE.InertAt i w ∧ ∀ n : ℕ, 1 ≤ n → i ^ n ∉ GeometricProLKernelSet p l Y
def KummerCoverFilledAtZero : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a c M : ℕ) y (w₀ : ValuationSubring (HE.Cl K)), Y.IsAdmissibleCurve p a → IsNonconstantExceptionalUnit p Y y → w₀.valuation y < 1 → 1 ≤ M →
  ∃ (Z : Cv K) (S' : Set (ValuationSubring Z.F)) (a' e : ℕ) (s : HE.Cl K) (τ : Z.G →* (kF (K := K) p)ˣ), s ^ l ^ c = y ∧ s ∈ Z.F ∧ a ∣ a' ∧ Z.IsAdmissibleCurve p a' ∧
    (⟨Z.F, S'⟩ : Cv K).IsAdmissibleCurve p a' ∧ Y.F ≤ Z.F ∧ (∀ w, Gd Z.F Z.S w ↔ Gd Y.F Y.S w) ∧ S' ⊆ Z.S ∧ GeometricProLKernelSet p l Y ⊆ GeometricProLKernelSet p l Z ∧ (∀ g ∈ HE.barPart (K := K) p Y.G, g ^ l ^ e ∈ Z.G) ∧
    Gd Z.F S' w₀ ∧ (∀ w, Gd Z.F S' w → ¬ Gd Y.F Y.S w → ∃ h ∈ Z.G, HE.act h w₀ = w) ∧ (∃ g ∈ Z.G, HE.Fr p g w₀ a') ∧ IsOpen (τ.ker : Set Z.G) ∧
    (∀ g : Z.G, τ g ^ l ^ e = 1 ∧ (g.1 ∈ GeometricProLKernelSet p l ⟨Z.F, S'⟩ → τ g = 1)) ∧ ∀ w, w ≠ ⊤ → ¬ Gd Z.F S' w → ∃ i : Z.G, HE.InertAt i.1 w ∧ τ i ^ M ≠ 1
def DigitRotationReduction : Prop := BinomialPolynomialDegrees → CharacterExponentPairLemma → DigitRotation
def TraceModPReduction : Prop := TripodFamilyFiniteFieldLemma → CharacterExponentPairLemma → PlacesBasicProperties → TraceModP
def CiOf : Prop := KummerCharacterDataExists₂ → Tm → DecompositionGroupBasics → TaU → TaK → CuspInertiaElementExists
def KummerCoverFilledAtZeroReduction : Prop := MoreConstantsStatement → PlacesBasicProperties → CoversAndCorrespondences → TaK → CuspInertiaElementExists → CuspRamifiedFiniteCharacter → KummerCoverFilledAtZero
def TripodDeterminantNonzeroZeroCase : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 _ θ => ∀ (Y : Cv K) a b x₁ x₂ y (ρ : Fin 2 → (Y.G →* G2 l)), Y.IsAdmissibleCurve p a → IsNonconstantExceptionalUnit p Y y → ZerosHavePrimePowerOrder l Y y → l ^ b ∣ p ^ a - 1 →
  IsHighExponentPair p l (l ^ b) x₁ x₂ → (∃ z : kF (K := K) p, z ≠ 0 ∧ ExponentPolynomialValue (K := K) p a (l ^ b) x₁ x₂ z = 0) → (∀ i : Fin 2, Rx p l Y y θ (l ^ b) (p ^ (i : ℕ) * x₁ % l ^ b) (p ^ (i : ℕ) * x₂ % l ^ b) (ρ i)) →
  ∃ (Y' : Cv K) (a' : ℕ) (ρ' : Fin 2 → (Y'.G →* G2 l)), Y'.IsAdmissibleCurve p a' ∧ Y.F ≤ Y'.F ∧ GeometricProLKernelSet p l Y ⊆ GeometricProLKernelSet p l Y' ∧
    (∀ i, Rp p l Y' (ρ' i) ∧ ∀ g ∈ Y'.G, tr l (ρ' i) g = tr l (ρ i) g) ∧ (∃ w g, Gd Y'.F Y'.S w ∧ g ∈ Y'.G ∧ HE.Fr p g w a' ∧ 𝒪.valuation (tr l (ρ 0) g) < 1) ∧
    ∀ w g n i, Gd Y'.F Y'.S w → ¬ Gd Y.F Y.S w → g ∈ Y'.G → HE.Fr p g w n → IsAlgebraic ℚ (tr l (ρ i) g) ∧ 𝒪.valuation (tr l (ρ i) g) < 1
def TripodDeterminantNoNonzeroZeroCase : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 _ θ => ∀ (Y : Cv K) a b x₁ x₂ y (ρ : Fin 2 → (Y.G →* G2 l)), Y.IsAdmissibleCurve p a → IsNonconstantExceptionalUnit p Y y → ZerosHavePrimePowerOrder l Y y → l ^ b ∣ p ^ a - 1 →
  IsHighExponentPair p l (l ^ b) x₁ x₂ → ¬ (∃ z : kF (K := K) p, z ≠ 0 ∧ ExponentPolynomialValue (K := K) p a (l ^ b) x₁ x₂ z = 0) → (∀ i : Fin 2, Rx p l Y y θ (l ^ b) (p ^ (i : ℕ) * x₁ % l ^ b) (p ^ (i : ℕ) * x₂ % l ^ b) (ρ i)) →
  ∃ (Y' : Cv K) (a' : ℕ) (ρ' : Fin 2 → (Y'.G →* G2 l)), Y'.IsAdmissibleCurve p a' ∧ Y.F ≤ Y'.F ∧ GeometricProLKernelSet p l Y ⊆ GeometricProLKernelSet p l Y' ∧
    (∀ i, Rp p l Y' (ρ' i) ∧ ∀ g ∈ Y'.G, tr l (ρ' i) g = tr l (ρ i) g) ∧ (∃ w g, Gd Y'.F Y'.S w ∧ g ∈ Y'.G ∧ HE.Fr p g w a' ∧ 𝒪.valuation (tr l (ρ 0) g) < 1) ∧
    ∀ w g n i, Gd Y'.F Y'.S w → ¬ Gd Y.F Y.S w → g ∈ Y'.G → HE.Fr p g w n → IsAlgebraic ℚ (tr l (ρ i) g) ∧ 𝒪.valuation (tr l (ρ i) g) < 1
def NonzeroZeroCaseReduction : Prop := R1 → FrobeniusElementsExist₃ → MoreConstantsStatement → PlacesBasicProperties → CoversAndCorrespondences → DigitRotation → TraceModP → RpF → TripodDeterminantNonzeroZeroCase
def NoNonzeroZeroCaseReduction : Prop := TripodSystemKummerElement → KummerElementPairStatement → PlacesBasicProperties → CoversAndCorrespondences → InertiaTransitiveOnRadicals → DigitRotation → TraceModP → RpF → InertiaQuasiUnipotent → KummerCoverFilledAtZero → CuspCoinvariantsNonUnit → TripodDeterminantNoNonzeroZeroCase
def PlacesOverSetAndGoodFrobenius : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (X : Cv K) (F : IntermediateField K (HE.Cl K)) (T : Set (ValuationSubring F)), FiniteDimensional K F → X.F ≤ F → X.S.Finite → T.Finite →
  ∃ S : Set (ValuationSubring F), S.Finite ∧ (∀ w, Gd F S w ↔ Gd X.F X.S w ∧ Gd F T w) ∧ ∃ w g n, Gd F S w ∧ g ∈ F.fixingSubgroup ∧ HE.Fr p g w n
def DeterminantOnWholeGroup : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) a b x₁ x₂ y (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) ρ (s : HE.Cl K), Y.IsAdmissibleCurve p a → IsNonconstantExceptionalUnit p Y y → l ^ b ∣ p ^ a - 1 →
  Rx p l Y y θ (l ^ b) x₁ x₂ ρ → s ^ l ^ b = y ^ x₁ / y ^ x₂ → ∀ g ∈ Y.G, ∀ (n : ℕ) (c : kF (K := K) p), HasFrobeniusDegree₃ p g n → g s = c * s → dt l ρ g = (p : EllAdicAlgClosure l) ^ n * θ c

end AffineCurveCorrespondences
end G
end PadicSections
