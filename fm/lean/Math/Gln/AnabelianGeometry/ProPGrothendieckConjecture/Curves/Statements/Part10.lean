import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.R
open IntermediateField Polynomial
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime]
def ValuationAtLeast₂ (a : Qb p) (r : ℝ) : Prop := ‖a‖ ≤ (p : ℝ) ^ (-r)
def HasValuationEq (a : Qb p) (r : ℝ) : Prop := ‖a‖ = (p : ℝ) ^ (-r)
def PadicElementCondition (a : Qb p) : Prop := ∃ n ≠ 0, a ^ p ^ n = a
variable (K : IntermediateField ℚ_[p] (Qb p)) (E : ℕ) (ϖ : Qb p)
def Ba : Prop := p ≠ 2 ∧ E ≠ 0 ∧ (∀ a, PadicElementCondition a → a ∈ K) ∧ ϖ ∈ K ∧ HasValuationEq ϖ (1 / E) ∧ ∀ a ∈ K, a ≠ 0 → ∃ n : ℤ, HasValuationEq a (n / E)
def GaloisSubgroupCondition (Z : Subgroup (Qb p ≃ₐ[K] Qb p)) : Prop := Z.Normal ∧ ∀ U : OpenNormalSubgroup (Qb p ≃ₐ[K] Qb p), ∃ e, (Z ⊔ U.toSubgroup).index = p ^ e
def IsModelPolynomialWithSmallRoots (b n d : ℕ) (β : Qb p) (S Ψ : (Qb p)[X]) (R : Set (Qb p)) : Prop := b ≠ 0 ∧ (∀ i, S.coeff i ∈ K ∧ Ψ.coeff i ∈ K ∧ ‖S.coeff i‖ ≤ 1 ∧ ‖Ψ.coeff i‖ ≤ 1) ∧ S.coeff 0 = 0 ∧ ‖S.coeff 1‖ = 1 ∧ ‖Ψ.coeff 0‖ = 1 ∧ ‖Ψ.coeff 1‖ = 1 ∧
  β ∈ K ∧ HasValuationEq β (n / E) ∧ 2 * n < E ∧ ¬ p ^ b ∣ n ∧ d * n.gcd (p ^ b - 1) = p ^ b - 1 ∧ p ^ b < d ^ 2 ∧ R = {w | (S ^ p ^ b + C β * Ψ).eval w = 0 ∧ ‖w‖ < 1}
def HasSmallDifferent (F : IntermediateField K (Qb p)) (l : ℝ) : Prop := FiniteDimensional K F ∧ ∀ z : F, HasValuationEq z.1 (1 / (E * Module.finrank K F)) → (p : ℝ) ^ (-l) ≤ ∏ᶠ (σ : F →ₐ[K] Qb p) (_ : σ ≠ F.val), ‖σ z / z - 1‖
def HasRootOfUnityLeadingTerms (c M : ℕ) (γ : ℝ) (a Ψ : (Qb p)[X]) (t : ℕ → Qb p) : Prop := ∀ m, a.coeff m ∈ K ∧ PadicElementCondition (t m) ∧ ValuationAtLeast₂ (ϖ ^ (p ^ c * M) * a.coeff m - t m) γ ∧ ∃ s, PadicElementCondition s ∧ ValuationAtLeast₂ (Ψ.coeff m - s) γ
end
def ForAllPolynomialConfigurations (T : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Qb p)) (_ : ℕ) (_ : Qb p), Subgroup (Qb p ≃ₐ[K] Qb p) → (_ _ : ℕ) → ℝ → Qb p → (_ _ : (Qb p)[X]) → Set (Qb p) → ((_ _ : (Qb p)[X]) → Set (Qb p) → Prop) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] K E ϖ Z b n d β S Ψ R, Ba K E ϖ → GaloisSubgroupCondition K Z → IsModelPolynomialWithSmallRoots K E b n d β S Ψ R → T p K E ϖ Z b d (n / E) β S Ψ R (IsModelPolynomialWithSmallRoots K E b n d β)
def R1 : Prop := ForAllPolynomialConfigurations fun p _ _ _ _ _ b _ μ β S Ψ R _ => R.ncard = p ^ b ∧ (∀ w ∈ R, HasValuationEq w (μ / p ^ b) ∧ HasValuationEq ((derivative (S ^ p ^ b + C β * Ψ)).eval w) μ ∧ ∀ w' ∈ R, w' ≠ w → HasValuationEq (w' - w) (μ / (p ^ b - 1))) ∧
  ∀ (z : Qb p) (ρ : ℝ), ‖z‖ < 1 → μ / (p ^ b - 1) < ρ → ValuationAtLeast₂ ((S ^ p ^ b + C β * Ψ).eval z) (μ + ρ) → ∃! w, w ∈ R ∧ ValuationAtLeast₂ (z - w) ρ
def R2 : Prop := ForAllPolynomialConfigurations fun p _ K E _ Z b d μ β S Ψ R _ => ∀ w ∈ R, (∀ w' ∈ R, ∃ σ ∈ Z, σ w = w') ∧ Module.finrank K K⟮w⟯ = p ^ b ∧ HasSmallDifferent K E K⟮w⟯ (μ / p ^ b) ∧ Module.finrank K (adjoin K R) = p ^ b * d ∧ ∃ τ ∈ Z, τ w = w ∧ ∃ ω, IsPrimitiveRoot ω d ∧
  ∀ w' ∈ R, w' ≠ w → ∃ D ∈ adjoin K R, τ D = ω * D ∧ D ^ (p ^ b - 1) * (derivative S).eval w ^ p ^ b = -β * (derivative Ψ).eval w ∧ ∃ A : (Qb p)[X], (∀ i, A.coeff i ∈ K⟮w⟯ ∧ ‖A.coeff i‖ ≤ 1) ∧ ValuationAtLeast₂ (w' - w - D - D ^ 2 * A.eval D) (1 / 4)
def LoneTermRamifies : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (Qb p)) E ϖ (F₁ F₂ : IntermediateField K (Qb p)) (τ : Qb p ≃ₐ[K] Qb p) (d c M : ℕ) (l N γ : ℝ) (ω A y z Y : Qb p) (B : ℕ → Qb p), Ba K E ϖ → HasSmallDifferent K E F₁ l → F₁ ≤ F₂ → Module.finrank K F₂ = Module.finrank K F₁ * d →
  (∀ a ∈ F₂, τ a ∈ F₂ ∧ (τ a = a ↔ a ∈ F₁)) → IsPrimitiveRoot ω d → ¬ p ∣ d * M → p ^ c < d → A ∈ F₂ → y ∈ F₂ → (∀ j, d * B j = ∑ i ∈ Finset.range d, ω⁻¹ ^ (j * i) * (τ ^ i) A) → 0 < γ → N + γ < 1 / 4 → ValuationAtLeast₂ A (-N) →
  (∀ j k, 1 ≤ k → k ≤ c → j * p ^ k ≡ 1 [MOD d] → ValuationAtLeast₂ (B j) 0) → ValuationAtLeast₂ z 0 → ValuationAtLeast₂ ((B 1 - z) * ϖ ^ (p ^ c * M) / y ^ p ^ (c + 1) - 1) γ → p ^ c * l < γ → 0 < N → ¬ ValuationAtLeast₂ (B 1) (-(N / p + p ^ c * l)) → Y ^ p - Y = τ A - A →
  ∃ σ : Qb p ≃ₐ[K] Qb p, (∀ a ∈ F₂, σ a = a) ∧ ‖σ Y - Y‖ = 1
def Bd (p E b d c i k M : ℕ) (μ γ : ℝ) : Prop := c < i ∧ i ≤ b ∧ p ^ c < d ∧ ¬ p ∣ M ∧ ∀ N : ℝ, N = p ^ c * M / E → N + γ < 1 / 4 ∧ (p ^ c + k) * μ / p ^ b < γ ∧ (p ^ c + k) * μ / p ^ b + μ / (p ^ b - 1) < N * (1 - 1 / p) ∧ N * (p ^ b - 1) * p ^ c < d * μ
def RamificationAuxiliaryStatement : Prop := ForAllPolynomialConfigurations fun p _ K E ϖ Z b d μ β _ Ψ R _ => ∀ c i k M γ a t, ∀ β₀ ∈ K, Bd p E b d c i k M μ γ → HasRootOfUnityLeadingTerms K ϖ c M γ a Ψ t → IsLeast {j | ¬ p ∣ j + 1 ∧ t (j + 1) ≠ 0} k → ValuationAtLeast₂ (β / β₀ ^ p ^ i - 1) γ →
  ∀ w ∈ R, ∀ w' ∈ R, w' ≠ w → ∀ Y, Y ^ p - Y = a.eval w' - a.eval w → ∃ σ ∈ Z, (∀ z ∈ R, σ z = z) ∧ ‖σ Y - Y‖ = 1
def C2 : Prop := ForAllPolynomialConfigurations fun p _ K E ϖ Z b d μ β _ Ψ R m => ∀ c i M γ a t S₁ Ψ₁ R₁ a₁ t₁, ∀ β₀ ∈ K, m S₁ Ψ₁ R₁ → Bd p E b d c i 0 M μ γ → HasRootOfUnityLeadingTerms K ϖ c M γ a Ψ t → HasRootOfUnityLeadingTerms K ϖ c M γ a₁ Ψ₁ t₁ → ValuationAtLeast₂ (β / β₀ ^ p ^ i - 1) γ →
  ∀ w ∈ R, ∀ w' ∈ R, ∀ z ∈ R₁, ∀ z' ∈ R₁, K⟮z⟯ = K⟮w⟯ → w' ≠ w → z' ≠ z → HasValuationEq (t 1 * (w' - w) - t₁ 1 * (z' - z)) (μ / (p ^ b - 1)) → ∀ Y, Y ^ p - Y = a.eval w' - a.eval w - a₁.eval z' + a₁.eval z →
    ∃ σ ∈ Z, (∀ x ∈ R ∪ R₁, σ x = x) ∧ ‖σ Y - Y‖ = 1
def ModelRootsLemma : Prop := (R1 → R2) ∧ (R1 → R2 → LoneTermRamifies → RamificationAuxiliaryStatement ∧ C2)
end ProPGrothendieck.CurveTowers.R
