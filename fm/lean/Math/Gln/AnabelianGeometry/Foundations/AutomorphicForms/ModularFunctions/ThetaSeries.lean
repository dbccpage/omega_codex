import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.BasicDefinitions
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.FiniteIndex

open NumberField

namespace PadicSections.G.HilbertQuasimodularForms

noncomputable section

def CongruentIntegerBox {F : Type} [Field F] [NumberField F] (m₀ : ℕ) (Z : ℝ) : Set (𝓞 F) :=
  {α | (2 : 𝓞 F) ^ m₀ ∣ α - 1 ∧ ∀ τ : T F, |τ (α : F)| ≤ Z}

def CongruentBoxRadius (a r : ℕ) : ℝ := ((2 : ℝ) ^ r) ^ ((1 : ℝ) - 2 / (a : ℝ))

def CongruentIntegerVectors {F : Type} [Field F] [NumberField F] (m₀ s : ℕ) : Set (Fin s → 𝓞 F) :=
  {x | ∀ i, (2 : 𝓞 F) ^ m₀ ∣ x i - 1}

def nn {F : Type} [Field F] [NumberField F] {s : ℕ} (x : Fin s → 𝓞 F) : 𝓞 F := ∑ i, x i ^ 2

def SquarePolynomialsOfMultidegree {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω)
    (s w : ℕ) : Submodule Ω ((Fin s → 𝓞 F) → Ω) :=
  Submodule.span Ω {f | ∃ e : Fin s → T F → ℕ, (∀ τ, ∑ i, e i τ = w) ∧
    f = fun x => ∏ i, ∏ τ, emb Ω hΩ τ (x i ^ 2) ^ e i τ}

def PolynomialWeightThetaSeries : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv →
  ∀ m₀ : ℕ, ∃ M : ℕ, M ≠ 0 ∧ ∀ (s : ℕ) (e : Fin s → T F → ℕ), 8 ∣ s → s ≠ 0 → 1 ≤ m₀ →
    BoundedQuasimodularSeries Ω abv M (fun τ => ((s / 2 + 2 * ∑ i, e i τ : ℕ) : ℤ))
      (fun ν => ∑ᶠ (x : Fin s → 𝓞 F) (_ : x ∈ CongruentIntegerVectors m₀ s ∧ nn x = ν), ∏ i, ∏ τ, emb Ω hΩ τ (x i ^ 2) ^ e i τ)

def BoxPointTrivialScalings : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ (a : ℕ) (C₁ : ℝ), 4 ≤ a → ∃ m₀ r₀ : ℕ, 4 ≤ m₀ ∧ ∀ r : ℕ, r₀ ≤ r →
    ∃ z : Fin a → 𝓞 F, (∀ i, z i ∈ CongruentIntegerBox m₀ (CongruentBoxRadius a r)) ∧
      ∀ (l : 𝓞 F) (z' : Fin a → 𝓞 F), (∀ i, z' i ∈ CongruentIntegerBox m₀ (C₁ * CongruentBoxRadius a r) ∧ (2 : 𝓞 F) ^ r ∣ z' i - l * z i) →
        (2 : 𝓞 F) ^ r ∣ l - 1

def S2 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ (m₀ : ℕ) (ε : ℝ), 0 < ε → ∃ Z₀ : ℝ, ∀ Z : ℝ, Z₀ ≤ Z →
    Z ^ (((2 * Module.finrank ℚ F : ℕ) : ℝ) - ε) ≤
      (({ν : 𝓞 F | ∃ y ∈ CongruentIntegerBox m₀ Z, ∃ y' ∈ CongruentIntegerBox m₀ Z, ν = y ^ 2 + y' ^ 2}.ncard : ℕ) : ℝ)

def OddProgressionProductTwoAdicSize : Prop := ∀ (r : ℕ) (U N c : ℤ), Odd N → ∃ q : ℤ,
  ∏ j ∈ Finset.Ico (1 : ℤ) ((2 : ℤ) ^ r), (U - (c + j) * N) = (2 : ℤ) ^ padicValNat 2 (2 ^ r - 1).factorial * q ∧
    (Odd q ↔ (2 : ℤ) ^ r ∣ U - c * N)

def ThetaSeriesWeightProperties : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv →
  (∀ (s w w' : ℕ), ∀ f ∈ SquarePolynomialsOfMultidegree Ω hΩ s w, ∀ g ∈ SquarePolynomialsOfMultidegree Ω hΩ s w', f * g ∈ SquarePolynomialsOfMultidegree Ω hΩ s (w + w')) ∧
  (∀ s : ℕ, (1 : (Fin s → 𝓞 F) → Ω) ∈ SquarePolynomialsOfMultidegree Ω hΩ s 0 ∧
    (fun x : Fin s → 𝓞 F => (((IntegerNormOfAlgebraicInteger (nn x) : ℤ) : Ω))) ∈ SquarePolynomialsOfMultidegree Ω hΩ s 1 ∧
    ∀ (i : Fin s) (φ : 𝓞 F →+ ℤ), ∃ f ∈ SquarePolynomialsOfMultidegree Ω hΩ s 1, ∀ (x : Fin s → 𝓞 F) (y : 𝓞 F), nn x ≠ 0 →
      nn x * y = ((IntegerNormOfAlgebraicInteger (nn x) : ℤ) : 𝓞 F) → f x = (((φ (x i ^ 2 * y) : ℤ) : Ω))) ∧
  ∀ m₀ : ℕ, 1 ≤ m₀ → ∃ M : ℕ, M ≠ 0 ∧ ∀ (s w : ℕ), 8 ∣ s → s ≠ 0 → ∀ f ∈ SquarePolynomialsOfMultidegree Ω hΩ s w,
    BoundedQuasimodularSeries Ω abv M (fun _ => ((s / 2 + 2 * w : ℕ) : ℤ))
      (fun μ => ∑ᶠ (x : Fin s → 𝓞 F) (_ : x ∈ CongruentIntegerVectors m₀ s ∧ nn x = μ), f x)

def CongruenceSqrtUniqueUpToScalar : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ (m₀ s r : ℕ) (γ : Fin s → 𝓞 F) (x x' : Fin s → 𝓞 F) (n n' : 𝓞 F), 1 ≤ m₀ - 1 → x ∈ CongruentIntegerVectors m₀ s →
    x' ∈ CongruentIntegerVectors m₀ s → (2 : 𝓞 F) ∣ n - 1 → (2 : 𝓞 F) ∣ n' - 1 →
    (∀ i, (2 : 𝓞 F) ^ (r + 1) ∣ x i ^ 2 - γ i * n ∧ (2 : 𝓞 F) ^ (r + 1) ∣ x' i ^ 2 - γ i * n') →
    ∃ l : 𝓞 F, ∀ i, (2 : 𝓞 F) ^ r ∣ x' i - l * x i

def BoxCountingAndLinearForms : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  (∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → {y : 𝓞 F | ∀ τ : T F, |τ (y : F)| ≤ t}.Finite ∧
    (({y : 𝓞 F | ∀ τ : T F, |τ (y : F)| ≤ t}.ncard : ℕ) : ℝ) ≤ C * t ^ Module.finrank ℚ F) ∧
  (∀ φ : 𝓞 F →+ ℤ, ∃ C : ℝ, ∀ (y : 𝓞 F) (t : ℝ), (∀ τ : T F, |τ (y : F)| ≤ t) → |((φ y : ℤ) : ℝ)| ≤ C * t) ∧
  ∀ (R : ℕ) (y : 𝓞 F), (R : 𝓞 F) ∣ y → (∀ τ : T F, |τ (y : F)| < (R : ℝ)) → y = 0

def PigeonholeForPairs : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∃ C : ℝ, ∀ (κ : F) (Z : ℝ) (n : ℕ) (α : Fin n → 𝓞 F), 2 ≤ n → Function.Injective α →
    (∀ k, ∃ α' : 𝓞 F, (α' : F) = κ * (α k : F)) →
    (∀ k (τ : T F), |τ (α k : F)| ≤ Z ∧ |τ (κ * (α k : F))| ≤ Z) →
    ∃ k k', k ≠ k' ∧ ∀ τ : T F,
      |τ ((α k : F) - (α k' : F))| ≤ C * Z * (n : ℝ) ^ (-(1 : ℝ) / (Module.finrank ℚ F : ℝ)) ∧
      |τ (κ * ((α k : F) - (α k' : F)))| ≤ C * Z * (n : ℝ) ^ (-(1 : ℝ) / (Module.finrank ℚ F : ℝ))

def WtOf : Prop := PolynomialWeightThetaSeries → BoxCountingAndLinearForms → ThetaSeriesWeightProperties
def BoxStatementOfParts : Prop := BoxCountingAndLinearForms → PigeonholeForPairs → BoxPointTrivialScalings
def SumOfTwoSquaresOfBoxCounting : Prop := BoxCountingAndLinearForms → PigeonholeForPairs → S2
def QuasimodularSeriesLemmaOfParts : Prop := BoxPointTrivialScalings → S2 → OddProgressionProductTwoAdicSize → ThetaSeriesWeightProperties → CongruenceSqrtUniqueUpToScalar → BoxCountingAndLinearForms → QuasimodularSeriesLemma

end

end PadicSections.G.HilbertQuasimodularForms
