import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part10

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.R
open IntermediateField Polynomial ProPGrothendieck.CurveTowers.R
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime]
def NegativePowerCoeff (ω : Qb p) (κ m : ℕ) : Qb p := (Ring.choose (-κ : ℤ) m : ℤ) * ω⁻¹ ^ (κ + m)
def HasInverseSquareLead (K : IntermediateField ℚ_[p] (Qb p)) (ϖ β ω : Qb p) (Ψ : (Qb p)[X]) (A i : ℕ) (l γ : ℝ) : Prop := PadicElementCondition ω ∧ ω ≠ 0 ∧ (∃ c ≠ 0, PadicElementCondition c ∧ ∀ m : ℕ, m * l ≤ 1 → ValuationAtLeast₂ (Ψ.coeff m - c * NegativePowerCoeff ω 2 m) γ) ∧ ∃ β₀ ∈ K, ValuationAtLeast₂ (β / (β₀ ^ p ^ i * ϖ ^ A) - 1) γ
end
def ModelParameterBounds (p E b d i k M : ℕ) (μ γ : ℝ) : Prop := i ≤ b ∧ p ^ i < d ∧ (M / E : ℝ) + γ < 1 / 4 ∧ (M / E : ℝ) * (p ^ b - 1) * p ^ i < d * μ ∧ k * μ / p ^ b < min γ (M / E / 2)
def NonPowerTermRamifies : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Qb p)) E ϖ (F₁ F₂ : IntermediateField K (Qb p)) (τ : Qb p ≃ₐ[K] Qb p) (d c : ℕ) (l N : ℝ) (ω A z Y : Qb p) (B : ℕ → Qb p), Ba K E ϖ → FiniteDimensional K F₁ → F₁ ≤ F₂ →
  Module.finrank K F₂ = Module.finrank K F₁ * d → (∀ a ∈ F₂, τ a ∈ F₂ ∧ (τ a = a ↔ a ∈ F₁)) → IsPrimitiveRoot ω d → ¬ p ∣ d → p ^ c < d → A ∈ F₂ → (∀ j, d * B j = ∑ i ∈ Finset.range d, ω⁻¹ ^ (j * i) * (τ ^ i) A) → 0 < l → 0 < N → N < 1 / 4 → ValuationAtLeast₂ A (-N) →
  (∀ j k, 1 ≤ k → k ≤ c → j * p ^ k ≡ 1 [MOD d] → ValuationAtLeast₂ (B j) 0) → ValuationAtLeast₂ z 0 → (∀ y ∈ F₂, ¬ ValuationAtLeast₂ ((B 1 - z) / y ^ p ^ (c + 1) - 1) l) → ¬ ValuationAtLeast₂ (B 1) (-(N / p + l)) → Y ^ p - Y = τ A - A →
  ∃ σ : Qb p ≃ₐ[K] Qb p, (∀ a ∈ F₂, σ a = a) ∧ ‖σ Y - Y‖ = 1
def NP : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Qb p)) E ϖ (F₁ F₂ : IntermediateField K (Qb p)) (d f f' A i κ T : ℕ) (l l' γ : ℝ) (ω w g : Qb p) (χ : (Qb p)[X]) (t : ℕ → Qb p), Ba K E ϖ → HasSmallDifferent K E F₁ l → F₁ ≤ F₂ →
  Module.finrank K F₂ = Module.finrank K F₁ * d → ¬ p ∣ d * A → PadicElementCondition ω → ω ≠ 0 → w ∈ F₂ → g ∈ F₂ → 0 < l → HasValuationEq w l → ValuationAtLeast₂ (ϖ ^ (p ^ f * A) * g ^ p ^ i / (ω + w) ^ 2 - 1) γ → γ < 1 / 4 → γ ≤ T * l → (∀ m, ‖χ.coeff m‖ ≤ 1) →
  (∀ m ≤ T, PadicElementCondition (t m) ∧ ValuationAtLeast₂ (χ.coeff m - t m) γ ∧ (t m ≠ 0 → p ^ f' ∣ m)) → κ ≤ T → t κ ≠ 0 → ¬ p ^ (f' + 1) ∣ κ → f + f' < i → p ^ i * (κ + 1) * l < l' → l' + κ * l ≤ γ → ∀ y ∈ F₂, ¬ ValuationAtLeast₂ (χ.eval w / y ^ p ^ i - 1) l'
def NonPowerAuxiliaryStatement : Prop := ∀ (q : ℕ) [Fact q.Prime] (s : ℕ → Qb q) (ω₀ : Qb q) (M j : ℕ), (∀ m, ‖s m‖ ≤ 1) → ‖s j‖ = 1 → ¬ q ∣ j → M ≠ 0 → ∃ A₀, ∀ A ≠ A₀, A ≠ 0 → ∀ᶠ i in Filter.atTop, ∃ k, ∀ K E ϖ Z b n d β Ψ R y γ ω c (a : (Qb q)[X]) (t : ℕ → Qb q) (μ : ℝ),
  Ba K E ϖ → GaloisSubgroupCondition K Z → IsModelPolynomialWithSmallRoots K E b n d β X Ψ R → μ = n / E → HasInverseSquareLead K ϖ β ω Ψ A i (μ / q ^ b) γ → ModelParameterBounds q E b d i k M μ γ → ω ^ q ^ y = ω₀ → ‖c‖ = 1 →
  (∀ m, a.coeff m ∈ K ∧ PadicElementCondition (t m) ∧ ValuationAtLeast₂ (ϖ ^ M * a.coeff m - t m) γ ∧ (m * (μ / q ^ b) ≤ 1 → ‖t m ^ q ^ y - c * s m‖ < 1)) →
  ∀ w ∈ R, ∀ w' ∈ R, w' ≠ w → ∀ Y, Y ^ q - Y = a.eval w' - a.eval w → ∃ σ ∈ Z, (∀ z ∈ R, σ z = z) ∧ ‖σ Y - Y‖ = 1
def DerivativeHasNegativePowerLead {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ_[p] (Qb p)) (ϖ ω t : Qb p) (a : (Qb p)[X]) (M κ : ℕ) (l γ : ℝ) : Prop :=
  ∀ m : ℕ, a.coeff m ∈ K ∧ ‖ϖ ^ M * a.coeff m‖ ≤ 1 ∧ ((m + 1) * l ≤ 1 → ValuationAtLeast₂ (ϖ ^ M * (derivative a).coeff m - t * NegativePowerCoeff ω κ m) γ)
def C2 : Prop := ForAllPolynomialConfigurations fun p _ K E ϖ Z b d μ β S Ψ R m => ∀ A i M κ γ ω ω₁ t a Ψ₁ R₁ a₁, S = X → m X Ψ₁ R₁ → HasInverseSquareLead K ϖ β ω Ψ A i (μ / p ^ b) γ → HasInverseSquareLead K ϖ β ω₁ Ψ₁ A i (μ / p ^ b) γ → ModelParameterBounds p E b d i (8 * p ^ i) M μ γ → ¬ p ^ i ∣ 2 * M + κ * A →
  PadicElementCondition t → t ≠ 0 → DerivativeHasNegativePowerLead K ϖ ω t a M (κ + 1) (μ / p ^ b) γ → DerivativeHasNegativePowerLead K ϖ ω₁ t a₁ M (κ + 1) (μ / p ^ b) γ → ∀ w ∈ R, ∀ w' ∈ R, ∀ z ∈ R₁, ∀ z' ∈ R₁, K⟮z⟯ = K⟮w⟯ → w' ≠ w → z' ≠ z →
  HasValuationEq ((w' - w) / ω ^ (κ + 1) - (z' - z) / ω₁ ^ (κ + 1)) (μ / (p ^ b - 1)) → ∀ Y, Y ^ p - Y = a.eval w' - a.eval w - a₁.eval z' + a₁.eval z → ∃ σ ∈ Z, (∀ x ∈ R ∪ R₁, σ x = x) ∧ ‖σ Y - Y‖ = 1
def InverseSquareModelRootsLemma : Prop := (R1 → R2 → NonPowerTermRamifies → NP → NonPowerAuxiliaryStatement) ∧ (R1 → R2 → ProPGrothendieck.CurveTowers.R.LoneTermRamifies → C2)
end ProPGrothendieck.CurveTowers.T.R
