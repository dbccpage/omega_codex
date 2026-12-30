import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusPlaces.HermiteFrobeniusStatement

noncomputable section

namespace PadicSections
namespace G

open Filter Topology

def DenseFrobeniusPowers.IsLimitLogarithm (l : ℕ) {K : Type} [NormedField K] (x a : K) : Prop :=
  Tendsto (fun n : ℕ => (x ^ l ^ n - 1) / (l : K) ^ n) atTop (𝓝 a)

open DenseFrobeniusPowers

def DenseFrobeniusPowers.HasDensePrimePowers {G : Type} [Group G] [TopologicalSpace G] (D : Set (G × ℕ)) : Prop :=
  (∀ d ∈ D, d.2.Prime) ∧ ∀ H : Subgroup G, IsOpen (H : Set G) → ∀ N : ℕ,
    Dense {h : H | ∃ d ∈ D, d.1 ∈ H ∧ N < d.2 ∧ ∃ j : ℕ, 1 ≤ j ∧ (h : G) = d.1 ^ j}

def DenseFrobeniusPowers.D1 {K : Type} [Field K] (S : Set (ValuationSubring K)) : Set (HE.GK K × ℕ) :=
  {d | d.2.Prime ∧ ∃ u : ValuationSubring (HE.Cl K), u ≠ ⊤ ∧ HE.below u ∉ S ∧ HE.Fr d.2 d.1 u 1}

def DegreeOnePlacesDensity : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite → HasDensePrimePowers (D1 S)

def PadicLogProperties : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (x y a b : PadicAlgCl l), (‖x - 1‖ < 1 → ∃ a ∈ IntermediateField.adjoin ℚ_[l] {x}, IsLimitLogarithm l x a) ∧
    (IsLimitLogarithm l x a → IsLimitLogarithm l y b → IsLimitLogarithm l (x * y) (a + b)) ∧ (IsLimitLogarithm l x 0 → ∃ k : ℕ, x ^ l ^ k = 1) ∧
    (‖x - 1‖ ≤ ‖(l : PadicAlgCl l)‖ ^ 2 → IsLimitLogarithm l x a → ‖a‖ = ‖x - 1‖)

def PadicSixExponentials : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (x y a : Fin 3 → PadicAlgCl l) (s : PadicAlgCl l), (∀ i, IsAlgebraic ℚ (x i) ∧ IsAlgebraic ℚ (y i) ∧
    IsLimitLogarithm l (x i) (a i) ∧ IsLimitLogarithm l (y i) (s * a i)) → LinearIndependent ℚ a → ∃ q : ℚ, s = q

def PadicExpOfLog : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (x a : ℂ_[l]), ‖x - 1‖ ≤ ‖(l : ℂ_[l])‖ ^ 2 → IsLimitLogarithm l x a → HasSum (fun n : ℕ => a ^ n / (n.factorial : ℂ_[l])) x

def PadicSchwarzLemma : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (a : ℕ → ℂ_[l]) (M r : ℝ), 0 ≤ r → r < 1 → (∀ n, ‖a n‖ ≤ M * r ^ n) → ∀ Z : Finset ℂ_[l],
    (∀ z ∈ Z, ‖z‖ ≤ 1 ∧ HasSum (fun n => a n * z ^ n) 0) → ∀ n, ‖a n‖ ≤ M * r ^ Z.card

def SiegelLemmaAuxiliaryPolynomial : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x y : Fin 3 → F), ∃ C : ℕ, ∀ L B : ℕ, 1 ≤ B → 2 * Module.finrank ℚ F * B ^ 3 ≤ L ^ 2 →
    ∃ p : Fin L × Fin L → ℤ, p ≠ 0 ∧ (∀ q, (p q).natAbs ≤ C ^ (L * B)) ∧ ∀ n : Fin 3 → ℕ, (∀ i, n i < B) →
      ∑ q, (p q : F) * (∏ i, x i ^ n i) ^ q.1.1 * (∏ i, y i ^ n i) ^ q.2.1 = 0

def PadicLiouvilleInequality : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (ι : F →+* PadicAlgCl l) (x y : Fin 3 → F), ∃ C : ℕ, ∀ (L B H : ℕ)
    (p : Fin L × Fin L → ℤ) (n : Fin 3 → ℕ) (v : F), 1 ≤ B → (∀ q, (p q).natAbs ≤ H) → (∀ i, n i ≤ B) →
    v = ∑ q, (p q : F) * (∏ i, x i ^ n i) ^ q.1.1 * (∏ i, y i ^ n i) ^ q.2.1 → v ≠ 0 → 1 ≤ ‖ι v‖ * ((H * C ^ (L * B) : ℕ) : ℝ) ^ Module.finrank ℚ F

def RatZlExtensionUniqueOdd : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ f f' : HE.GK ℚ →* Multiplicative ℤ_[l], Continuous f → Continuous f' →
    ∃ a b : ℤ_[l], (a ≠ 0 ∨ b ≠ 0) ∧ ∀ g, a * (f g).toAdd = b * (f' g).toAdd

def RatAbelianPGroupCharacterProperty : Prop :=
  ∀ (l p : ℕ), l.Prime → p.Prime → p ≠ l → ∀ (A : Type) [CommGroup A] [Finite A], IsPGroup l A → ∀ f : HE.GK ℚ →* A,
    IsOpen (f.ker : Set (HE.GK ℚ)) → ∀ u : ValuationSubring (HE.Cl ℚ), u.valuation p < 1 → ∀ i, HE.InertAt i u → f i ^ (p - 1) = 1

def RatNoUnramifiedExtension : Prop :=
  ∀ H : Subgroup (HE.GK ℚ), H.Normal → IsOpen (H : Set (HE.GK ℚ)) →
    (∀ u : ValuationSubring (HE.Cl ℚ), u ≠ ⊤ → ∀ i, HE.InertAt i u → i ∈ H) → H = ⊤

def GaloisNumberFieldValuationOddPrime : Prop :=
  ∀ l : ℕ, l.Prime → l ≠ 2 → ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (V : ValuationSubring L), V.valuation l < 1 →
    (∀ σ : L ≃ₐ[ℚ] L, ∀ a ∈ V, V.valuation (σ a - a) < 1) → IsEmpty ((L ≃ₐ[ℚ] L) ≃* Multiplicative (ZMod l × ZMod l))

def GaloisGroupEmbedsInRatGalois : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite → ∃ (j : HE.GK K →* HE.GK ℚ) (N : ℕ),
    IsOpenEmbedding j ∧ ∀ (g : HE.GK K) (p : ℕ), N < p → (j g, p) ∈ D1 (∅ : Set (ValuationSubring ℚ)) → (g, p) ∈ D1 S

def ExistsCyclotomicCharacter : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], ∃ χ : HE.GK ℚ →* ℤ_[l], Continuous χ ∧ ∀ d ∈ D1 (∅ : Set (ValuationSubring ℚ)), d.2 ≠ l → χ d.1 = d.2

def PadicSixExponentialsReduction : Prop := PadicLogProperties → PadicExpOfLog → PadicSchwarzLemma → SiegelLemmaAuxiliaryPolynomial → PadicLiouvilleInequality → PadicSixExponentials

def RatZlExtensionOddReduction : Prop := RatAbelianPGroupCharacterProperty → RatNoUnramifiedExtension → GaloisNumberFieldValuationOddPrime → RatZlExtensionUniqueOdd

def DegreeOnePlacesDensityReduction : Prop := HermiteFrobeniusOpenSubgroup → DegreeOnePlacesDensity

def DenseFrobeniusPowers.IsMarkedFrobenius {K : Type} [Field K] (S : Set (ValuationSubring K)) (g : HE.GK K) (p : ℕ) : Prop := (g, p) ∈ DenseFrobeniusPowers.D1 S

def DenseFrobeniusPowers.RelationHasDensePrimePowers {G : Type} [Group G] [TopologicalSpace G] (Fr : G → ℕ → Prop) : Prop := DenseFrobeniusPowers.HasDensePrimePowers {d : G × ℕ | Fr d.1 d.2}

end G
end PadicSections
