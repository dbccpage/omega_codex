import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.FreeGroupRelations
import Gln.AnabelianGeometry.Foundations.Algebra.PowerSeriesCharts.FractionFieldCoefficients
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WeightTwo.CommonIdempotent
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.ThetaSeries
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ProModularity.Part03

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PrimeExponentGaloisCohomology

open Classical Finset NumberField
open IsLocalRing Polynomial
open scoped NNReal
open MarkedProTwoPresentation (PS up)
open HilbertQuasimodularForms (T BoundedQuasimodularSeries emb nn IntegerNormOfAlgebraicInteger Tr)

variable (l : ℕ) [Fact l.Prime]

def PowerSeriesIdealProperty : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedBase l O → ∀ (σ : Type) [Fintype σ] (Q : Ideal (PS σ O)) (f : PS σ O),
  Q.IsPrime → (l : PS σ O) ∉ Q → f ∉ Q →
    ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra O O') (_ : Module.Finite O O') (_ : CharZero O') (ξ : PS σ O →ₐ[O] O'), Q ≤ RingHom.ker ξ ∧ ξ f ≠ 0

def NN : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedBase l O → ∀ (σ : Type) [Fintype σ] (Q : Ideal (PS σ O)), Q.IsPrime → (l : PS σ O) ∉ Q →
  ∃ (e : ℕ) (φ : PS (Fin e) O →ₐ[O] PS σ O ⧸ Q), Function.Injective φ ∧ φ.toRingHom.Finite ∧
    ringKrullDim (PS σ O ⧸ Q) = ((e + 1 : ℕ) : WithBot ℕ∞)

def PowerSeriesIdealStatement₃ : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedBase l O → ∀ (σ : Type) [Fintype σ] (Q : Ideal (PS σ O)) (e : ℕ)
  (φ : PS (Fin e) O →ₐ[O] PS σ O ⧸ Q), Q.IsPrime → (l : PS σ O) ∉ Q → Function.Injective φ →
  φ.toRingHom.Finite → ringKrullDim (PS σ O ⧸ Q) = ((e + 1 : ℕ) : WithBot ℕ∞) →
  ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [Module.Finite O O'] [CharZero O'] (x : PS σ O ⧸ Q →ₐ[O] O'), ∃ C : ℕ, ∀ (t : PS σ O ⧸ Q) (k : ℕ), 1 ≤ k →
    ¬ (l : O') ^ k ∣ x t → ∃ f : PS (Fin e) O, f ∉ maximalIdeal (PS (Fin e) O) ^ (C * k) ∧ t ∣ φ f

def PowerSeriesUniformBound : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedBase l O → ∀ e : ℕ, ∃ C : ℕ, ∀ (f : PS (Fin e) O) (ν n : ℕ),
  f ∉ maximalIdeal (PS (Fin e) O) ^ ν →
    Module.length (PS (Fin e) O) (PS (Fin e) O ⧸ (Ideal.span {f} ⊔ maximalIdeal (PS (Fin e) O) ^ n)) ≤
      ((C * ν * n ^ e : ℕ) : ℕ∞)

def Og : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedBase l O → ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [Module.Finite O O'] [CharZero O'] (P : ℕ) (L : Submodule O (Fin P → O')) (t : Fin P → L) (n ℓ : ℕ),
  Module.length O (L ⧸ (Submodule.pi Set.univ
      (fun _ : Fin P => (Ideal.span {(l : O') ^ (2 * n + 1)}).restrictScalars O)).comap L.subtype) ≤
    ((ℓ * n : ℕ) : ℕ∞) → 1 ≤ n →
  (l : O') ^ (n * (P - ℓ)) ∣ (Matrix.of fun i j => ((t j : Fin P → O') i)).det

def PowerSeriesQuotientProperty : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedBase l O →
  ∀ (σ : Type) [Fintype σ] (Q : Ideal (MarkedProTwoPresentation.PS σ O)) (D b : ℕ) (c C : ℝ) (O' : Type) [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra O O'] [Module.Finite O O'] [CharZero O'] (x : MarkedProTwoPresentation.PS σ O ⧸ Q →ₐ[O] O'),
  Q.IsPrime → ringKrullDim (MarkedProTwoPresentation.PS σ O ⧸ Q) ≤ ((1 + D : ℕ) : WithBot ℕ∞) → 1 ≤ D → 1 ≤ b → 0 < c →
  ∃ c' > (0 : ℝ), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ (O'' : Type) [CommRing O''] [IsDomain O''] [IsDiscreteValuationRing O''] [Algebra O O'']
      [Module.Finite O O''] [CharZero O''] (P : ℕ) (ξ : Fin P → (MarkedProTwoPresentation.PS σ O ⧸ Q →ₐ[O] O''))
      (t : Fin P → MarkedProTwoPresentation.PS σ O ⧸ Q) (ω : ℕ), c * (d : ℝ) ^ D ≤ P →
      (∀ π i, PrimeDvdPowImage l (ξ π) (Ideal.Quotient.mk Q (MvPowerSeries.X i)) b) →
      (ω : ℝ) ≤ C * (d : ℝ) ^ (D + 1) * Real.log d →
      ¬ (l : O'') ^ ω ∣ (Matrix.of fun π j => ξ π (t j)).det →
      ∀ k : ℕ, (k : ℝ) ≤ c' * d / Real.log d ^ D → ∀ u, (∀ π, ξ π u = 0) → (l : O') ^ k ∣ x u

def HasCoefficientGrowthBound (O : Type) [CommRing O] {σ : Type} (h n : ℕ) (f : PS σ (FractionRing O)) : Prop :=
  ∀ m : σ →₀ ℕ, ∃ c : O, (MvPowerSeries.coeff m f) ^ h * (l : FractionRing O) ^ m.degree =
    (l : FractionRing O) ^ n * algebraMap O (FractionRing O) c

def PolynomialLimitSeries (O σ : Type) [CommRing O] (h : ℕ) : Set (PS σ (FractionRing O)) :=
  {f | HasCoefficientGrowthBound l O h 0 f ∧ ∀ n, ∃ p : MvPolynomial σ (FractionRing O), HasCoefficientGrowthBound l O h n (f - (p : PS σ (FractionRing O)))}

def PolynomialLimitSeriesProperty : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedBase l O →
  ∀ (σ : Type) [Fintype σ] (h : ℕ), 1 ≤ h →
    ∃ (B : Subring (PS σ (FractionRing O))) (ν : Valuation B ℝ≥0), (B : Set _) = PolynomialLimitSeries l O σ h ∧
      (∀ f : PS σ O, up O σ f ∈ B) ∧
      (∀ (f : B) (n : ℕ), ν f ≤ 2⁻¹ ^ n ↔ HasCoefficientGrowthBound l O h n (f : PS σ (FractionRing O))) ∧
      (∀ f : B, f ≠ 0 → ∃ n : ℕ, ν f = 2⁻¹ ^ n) ∧
      (∀ r : ℕ → B, (∀ n, HasCoefficientGrowthBound l O h n ((r (n + 1) : PS σ (FractionRing O)) - (r n : PS σ (FractionRing O)))) →
        ∃ y : B, ∀ n, HasCoefficientGrowthBound l O h n ((y : PS σ (FractionRing O)) - (r n : PS σ (FractionRing O)))) ∧
      ∀ n, ∀ f ∈ maximalIdeal (PS σ O) ^ n, HasCoefficientGrowthBound l O h n (up O σ f)

def PowerSeriesCoefficientExtension : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedBase l O →
  ∀ (σ : Type) [Fintype σ] (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra O O'] [Module.Finite O O'] [CharZero O'] (x : PS σ O →ₐ[O] O'),
    ∃ h₀ : ℕ, ∀ h, h₀ ≤ h → ∀ (f : PS σ O) (n : ℕ), HasCoefficientGrowthBound l O h n (up O σ f) → (l : O') ^ n ∣ x f ^ h

def PowerSeriesPolynomialProperty : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedBase l O →
  ∀ (σ : Type) [Fintype σ] (F : (PS σ O)[X]), F.Monic → Irreducible F →
    ∃ h₀ : ℕ, ∀ h, h₀ ≤ h → ∀ G : (PS σ (FractionRing O))[X], G.Monic → G ∣ F.map (up O σ) →
      (∀ i, HasCoefficientGrowthBound l O h 0 (G.coeff i)) → G = 1 ∨ G = F.map (up O σ)

def Lw : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedBase l O →
  ∀ (σ : Type) [Fintype σ] (h : ℕ), 1 ≤ h → ∀ (a b : PS σ O) (M : (PS σ O)[X]) (κ N : ℕ),
    M.Monic → 1 ≤ M.natDegree → HasCoefficientGrowthBound l O h κ (up O σ a) → ¬ HasCoefficientGrowthBound l O h (κ + 1) (up O σ a) →
    HasCoefficientGrowthBound l O h (M.natDegree * κ * (N + 1)) (up O σ ((M.scaleRoots a).eval b)) →
    ∃ r ∈ PolynomialLimitSeries l O σ h, HasCoefficientGrowthBound l O h (κ + N) (up O σ b - up O σ a * r)

section
open Matrix
def CommutingMatricesModPrime : Prop := ∀ h : ℕ, h ≠ 0 → ∀ (ι : Type) (t : ι → Matrix (Fin h) (Fin h) (ZMod l)),
  (∀ i j, Commute (t i) (t j)) → (∀ i, t i *ᵥ (1 : Fin h → ZMod l) = 0) →
  ∃ e ∈ Algebra.adjoin (ZMod l) (Set.range t), e * e = e ∧ e ≠ 0 ∧ ∀ i, t i ^ h * e = 0

def PadicMatrixUnitLemma : Prop := ∀ (n : ℕ) (B P : Matrix (Fin n) (Fin n) (PadicAlgCl l)) (D : Fin n → PadicAlgCl l)
  (e : Matrix (Fin n) (Fin n) ℤ), IsUnit P → B * P = P * Matrix.diagonal D →
  (∀ i j, ‖B i j - (e i j : PadicAlgCl l)‖ < 1) →
  e.map (Int.castRingHom (ZMod l)) * e.map (Int.castRingHom (ZMod l)) =
    e.map (Int.castRingHom (ZMod l)) →
  (Finset.univ.filter fun i => ‖D i‖ = 1).card = (e.map (Int.castRingHom (ZMod l))).rank
end

def IsTotallyRealNonarchimedeanData (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ) : Prop :=
  IsTotallyReal F ∧ 2 ≤ Module.finrank ℚ F ∧ NumberField Ω ∧ IsNonarchimedean abv ∧ abv (l : Ω) < 1

def CongruentOneBoundedIntegers {F : Type} [Field F] [NumberField F] (m₀ : ℕ) (Z : ℝ) : Set (𝓞 F) :=
  {α | (l : 𝓞 F) ^ m₀ ∣ α - 1 ∧ ∀ τ : T F, |τ (α : F)| ≤ Z}

def PrimePowerRadius (a r : ℕ) : ℝ := ((l : ℝ) ^ r) ^ ((1 : ℝ) - 2 / (a : ℝ))

def CongruentOneTuples {F : Type} [Field F] [NumberField F] (m₀ s : ℕ) : Set (Fin s → 𝓞 F) :=
  {x | ∀ i, (l : 𝓞 F) ^ m₀ ∣ x i - 1}

def AbsoluteValueCoefficientFieldLemma : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), IsTotallyRealNonarchimedeanData l F Ω abv →
  ∀ m₀ : ℕ, ∃ M : ℕ, M ≠ 0 ∧ ∀ (s : ℕ) (e : Fin s → T F → ℕ), 8 ∣ s → s ≠ 0 → 1 ≤ m₀ →
    BoundedQuasimodularSeries Ω abv M (fun τ => ((s / 2 + 2 * ∑ i, e i τ : ℕ) : ℤ))
      (fun ν => ∑ᶠ (x : Fin s → 𝓞 F) (_ : x ∈ CongruentOneTuples l m₀ s ∧ nn x = ν), ∏ i, ∏ τ, emb Ω hΩ τ (x i ^ 2) ^ e i τ)

def TotallyRealParameterChoice : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ (a : ℕ) (C₁ : ℝ), 4 ≤ a → ∃ m₀ r₀ : ℕ, 4 ≤ m₀ ∧ ∀ r : ℕ, r₀ ≤ r →
    ∃ z : Fin a → 𝓞 F, (∀ i, z i ∈ CongruentOneBoundedIntegers l m₀ (PrimePowerRadius l a r)) ∧
      ∀ (t : 𝓞 F) (z' : Fin a → 𝓞 F), (∀ i, z' i ∈ CongruentOneBoundedIntegers l m₀ (C₁ * PrimePowerRadius l a r) ∧ (l : 𝓞 F) ^ r ∣ z' i - t * z i) →
        (l : 𝓞 F) ^ r ∣ t - 1

def TotallyRealEpsilonBound : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ (m₀ : ℕ) (ε : ℝ), 0 < ε → ∃ Z₀ : ℝ, ∀ Z : ℝ, Z₀ ≤ Z →
    Z ^ (((2 * Module.finrank ℚ F : ℕ) : ℝ) - ε) ≤
      (({ν : 𝓞 F | ∃ y ∈ CongruentOneBoundedIntegers l m₀ Z, ∃ y' ∈ CongruentOneBoundedIntegers l m₀ Z, ν = y ^ 2 + y' ^ 2}.ncard : ℕ) : ℝ)

def ProgressionProductPrimePower : Prop := ∀ (r : ℕ) (U N c : ℤ), ¬ (l : ℤ) ∣ N → ∃ q : ℤ,
  ∏ j ∈ Finset.Ico (1 : ℤ) ((l : ℤ) ^ r), (U - (c + j) * N) = (l : ℤ) ^ padicValNat l (l ^ r - 1).factorial * q ∧
    (¬ (l : ℤ) ∣ q ↔ (l : ℤ) ^ r ∣ U - c * N)

def TotallyRealAbsoluteValueStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), IsTotallyRealNonarchimedeanData l F Ω abv →
  (∀ (s w w' : ℕ), ∀ f ∈ HilbertQuasimodularForms.SquarePolynomialsOfMultidegree Ω hΩ s w, ∀ g ∈ HilbertQuasimodularForms.SquarePolynomialsOfMultidegree Ω hΩ s w', f * g ∈ HilbertQuasimodularForms.SquarePolynomialsOfMultidegree Ω hΩ s (w + w')) ∧
  (∀ s : ℕ, (1 : (Fin s → 𝓞 F) → Ω) ∈ HilbertQuasimodularForms.SquarePolynomialsOfMultidegree Ω hΩ s 0 ∧
    (fun x : Fin s → 𝓞 F => (((IntegerNormOfAlgebraicInteger (nn x) : ℤ) : Ω))) ∈ HilbertQuasimodularForms.SquarePolynomialsOfMultidegree Ω hΩ s 1 ∧
    ∀ (i : Fin s) (φ : 𝓞 F →+ ℤ), ∃ f ∈ HilbertQuasimodularForms.SquarePolynomialsOfMultidegree Ω hΩ s 1, ∀ (x : Fin s → 𝓞 F) (y : 𝓞 F), nn x ≠ 0 →
      nn x * y = ((IntegerNormOfAlgebraicInteger (nn x) : ℤ) : 𝓞 F) → f x = (((φ (x i ^ 2 * y) : ℤ) : Ω))) ∧
  ∀ m₀ : ℕ, 1 ≤ m₀ → ∃ M : ℕ, M ≠ 0 ∧ ∀ (s w : ℕ), 8 ∣ s → s ≠ 0 → ∀ f ∈ HilbertQuasimodularForms.SquarePolynomialsOfMultidegree Ω hΩ s w,
    BoundedQuasimodularSeries Ω abv M (fun _ => ((s / 2 + 2 * w : ℕ) : ℤ))
      (fun μ => ∑ᶠ (x : Fin s → 𝓞 F) (_ : x ∈ CongruentOneTuples l m₀ s ∧ nn x = μ), f x)

def CongruentOneTuplesComparison : Prop := l ≠ 2 → ∀ (F : Type) [Field F] [NumberField F] (m₀ s r : ℕ) (γ x x' : Fin s → 𝓞 F) (n n' : 𝓞 F), 1 ≤ m₀ →
  x ∈ CongruentOneTuples l m₀ s → x' ∈ CongruentOneTuples l m₀ s → (l : 𝓞 F) ∣ n - 1 → (l : 𝓞 F) ∣ n' - 1 →
  (∀ i, (l : 𝓞 F) ^ r ∣ x i ^ 2 - γ i * n ∧ (l : 𝓞 F) ^ r ∣ x' i ^ 2 - γ i * n') →
  ∃ t : 𝓞 F, ∀ i, (l : 𝓞 F) ^ r ∣ x' i - t * x i

def CoefficientFieldLemmaOddPrime : Prop := l ≠ 2 → ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), IsTotallyRealNonarchimedeanData l F Ω abv →
  ∃ (M w₀ d₀ c : ℕ), M ≠ 0 ∧ ∀ d j : ℕ, d₀ ≤ d →
    ∃ (n : ℕ) (A : Fin n → 𝓞 F → ℤ) (ν : Fin n ↪ 𝓞 F),
      (d : ℝ) ^ ((2 * Module.finrank ℚ F : ℕ) - 1 / 4 : ℝ) ≤ (n : ℝ) ∧
        ∀ i, BoundedQuasimodularSeries Ω abv M (fun _ => ((w₀ + 2 * d + 2 * j : ℕ) : ℤ)) (fun μ => ((A i μ : ℤ) : Ω)) ∧
          Tr (ν i) ≤ ((c * d ^ 2 : ℕ) : ℤ) ∧ ¬ (l : ℤ) ∣ A i (ν i) ∧
          ∀ μ : 𝓞 F, (A i μ ≠ 0 → (l : 𝓞 F) ∣ μ - 1) ∧
            |A i μ| ≤ ((c : ℤ) * ((d : ℤ) + |Tr μ|)) ^ (c * (d + j)) ∧
            (μ ≠ ν i → Tr μ ≤ 2 * Tr (ν i) → (l : ℤ) ∣ A i μ)

def PowerSeriesIdealPropertyReduction : Prop := NN l → PowerSeriesIdealProperty l
def NNOf : Prop := MarkedProTwoPresentation.PowerSeriesDimensionFormula → NN l
def VariablePrimeReductionFirst : Prop := PolynomialLimitSeriesProperty l → MarkedProTwoPresentation.ReducedDegreePairLemma → MarkedProTwoPresentation.ValuationExtendsToAlgebraic → Lw l
def NrOf : Prop := MarkedProTwoPresentation.PowerSeriesDimensionFormula → PolynomialLimitSeriesProperty l → PowerSeriesCoefficientExtension l → PowerSeriesPolynomialProperty l → Lw l → MarkedProTwoPresentation.ValuationExtendsToAlgebraic → PowerSeriesIdealStatement₃ l
def PowerSeriesQuotientReduction : Prop := NN l → PowerSeriesIdealStatement₃ l → PowerSeriesUniformBound l → Og l → PowerSeriesQuotientProperty l
def VariablePrimeReductionThird : Prop := MarkedProTwoPresentation.PowerSeriesDimensionFormula → MarkedProTwoPresentation.PowerSeriesPrimePairDimension → MarkedProTwoPresentation.PowerSeriesSystemPrimeLemma → MarkedProTwoPresentation.PowerSeriesFlatness₂ → PowerSeriesIdealProperty l → PowerSeriesRelationsProperty l
def PTOf : Prop := MarkedProTwoPresentation.PowerSeriesDimensionFormula → MarkedProTwoPresentation.LocalDomainStatement → MarkedProTwoPresentation.TraceDeterminantEquationsLemma → PowerSeriesIdealProperty l → PowerSeriesRelationsProperty l → MarkedRelationsRingProperty l → MarkedRelationsPointProperty l
def WtOf : Prop := AbsoluteValueCoefficientFieldLemma l → HilbertQuasimodularForms.BoxCountingAndLinearForms → TotallyRealAbsoluteValueStatement l
def CoefficientFieldOddPrimeReduction : Prop := TotallyRealParameterChoice l → TotallyRealEpsilonBound l → ProgressionProductPrimePower l → TotallyRealAbsoluteValueStatement l → CongruentOneTuplesComparison l → HilbertQuasimodularForms.BoxCountingAndLinearForms → CoefficientFieldLemmaOddPrime l
def SeriesRelationOfDistinctMaxima : Prop := l ≠ 2 → MD.ValuationDeterminants.WeightSetZeroEstimate → MD.ValuationDeterminants.IndependenceOfDistinctMaxima → CoefficientFieldLemmaOddPrime l → PadicProModularity.SeriesRelationProperty l

end PrimeExponentGaloisCohomology
end G
end PadicSections
