import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterAction.CoefficientRings
noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Polynomial
def ClassStatement₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (O R R₀ : Type) [CommRing O] [Algebra ℤ_[l] O] [Ring R] [Algebra O R] [Ring R₀] [Algebra (ZMod l) R₀] (D : CoefficientRingDerivationData l O R R₀), (∀ v : ℕ, ∃ ε, D.IsPrimePowerUnitResidue v ε) ∧ (∀ n : ℕ, 1 ≤ n → (∀ θ, D.GG n θ → D.GG n θ⁻¹ ∧ ∃ (c : R₀ →ₗ[ZMod l] R₀) (m : ℕ), D.IsResidueClassAtDepth n (θ.toLinearMap - 1) c ∧ IsDer c ∧ RaisesDegreeAtMost D.A m c ∧
      (c = 0 → D.GG (n + 1) θ) ∧ D.IsResidueClassAtDepth n (θ⁻¹.toLinearMap - 1) (-c) ∧ ∀ θ' c', D.GG n θ' → D.IsResidueClassAtDepth n (θ'.toLinearMap - 1) c' → D.GG n (θ * θ') ∧ D.IsResidueClassAtDepth n ((θ * θ').toLinearMap - 1) (c + c')) ∧
    ∀ y : R, ∃ (w : Rˣ) (θ : R ≃ₐ[O] R), (w : R) = 1 + D.ϖ ^ n • y ∧ (∀ x, θ x = w * x * ↑w⁻¹) ∧ D.GG n θ ∧ D.IsResidueClassAtDepth n (θ.toLinearMap - 1) (adjointLinearMap₃ (ZMod l) (D.red y))) ∧
  ∀ θ : ℕ → (R ≃ₐ[O] R), D.GG 0 (θ 0) → (∀ n, D.GG n ((θ n)⁻¹ * θ (n + 1))) → ∃ θ', ∀ n, D.GG n ((θ n)⁻¹ * θ')
def ElementClassProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (O R R₀ : Type) [CommRing O] [Algebra ℤ_[l] O] [Ring R] [Algebra O R] [Ring R₀] [Algebra (ZMod l) R₀] (D : CoefficientRingDerivationData l O R R₀) (φ : R ≃ₐ[O] R), D.GG (2 * D.e) φ →
  (∀ z : O, ∃ ψ, D.IsAdicPowerOfAut φ ψ z ∧ Commute ψ φ ∧ ∀ (m : ℕ) c, D.IsResidueClassAtDepth m (z • (φ.toLinearMap - 1)) c → D.GG m ψ ∧ D.IsResidueClassAtDepth m (ψ.toLinearMap - 1) c) ∧
  (∀ ψ ψ' (z z' : O), D.GG (2 * D.e) ψ → D.GG (2 * D.e) ψ' → D.IsAdicPowerOfAut φ ψ z → D.IsAdicPowerOfAut φ ψ' z' → (z = z' → ψ = ψ') ∧ D.IsAdicPowerOfAut φ (ψ * ψ') (z + z')) ∧
  ∃ L : R →ₗ[O] R, (∀ x y, L (x * y) = L x * y + x * L y) ∧ (∀ x ∈ D.I, L x ∈ D.I) ∧ (∀ k : ℕ, D.IsDivisibleByUniformizerPow₂ (2 * k * D.e) ((φ ^ l ^ k).toLinearMap - 1 - ((l : O) ^ k) • L)) ∧
    (∀ m : ℕ, 2 * D.e ≤ m → D.GG m φ → D.IsDivisibleByUniformizerPow₂ (2 * m - D.e) (φ.toLinearMap - 1 - L)) ∧ ∀ γ (N : ℕ) c, D.GG 1 γ → 1 ≤ N →
      (D.IsResidueClassAtDepth N ((γ⁻¹ * φ * γ * φ⁻¹).toLinearMap - 1) c ↔ D.IsResidueClassAtDepth N (γ⁻¹.toLinearMap * L * γ.toLinearMap - L) c)
def AuxiliaryClassStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (O R R₀ : Type) [CommRing O] [Algebra ℤ_[l] O] [Ring R] [Algebra O R] [Ring R₀] [Algebra (ZMod l) R₀] (D : CoefficientRingDerivationData l O R R₀) (v : ℕ) (ε : ZMod l) φ (a : ℤ) (u : Fin 4 → ℤ), 1 ≤ v → D.IsPrimePowerUnitResidue v ε → D.IsFirstOrderDerivationExpansion v φ a u → D.GG (D.e * v) φ ∧ D.IsResidueClassAtDepth (D.e * v) (φ.toLinearMap - 1) (ε • D.dd a u) ∧
  ∀ γ (M : ℕ) f, 1 ≤ M → D.GG M γ → D.IsResidueClassAtDepth M (γ.toLinearMap - 1) f → D.IsResidueClassAtDepth (M + D.e * v) ((γ⁻¹ * φ * γ * φ⁻¹).toLinearMap - 1) (ε • (D.dd a u * f - f * D.dd a u))
def AuxiliaryStatementTwenty : Prop := ∀ (l : ℕ) [Fact l.Prime] (O R R₀ : Type) [CommRing O] [Algebra ℤ_[l] O] [Ring R] [Algebra O R] [Ring R₀] [Algebra (ZMod l) R₀] (D : CoefficientRingDerivationData l O R R₀) (v : ℕ) (ε : ZMod l) φ (a : ℤ) (u : Fin 4 → ℤ), 3 ≤ v → D.IsPrimePowerUnitResidue v ε → D.IsFirstOrderDerivationExpansion v φ a u → ¬ (l : ℤ) ∣ a → (∃ i, ¬ (l : ℤ) ∣ u i) → ∀ γ, D.GG (D.e * (v + 2)) γ →
  (γ⁻¹ * φ * γ = φ → ∃ z : O, D.IsAdicPowerOfAut φ γ (D.ϖ ^ (2 * D.e) * z)) ∧ ∀ (M n : ℕ) η, D.e * (v + 2) ≤ M → D.IsResidueClassAtDepth (M + D.e * v) ((γ⁻¹ * φ * γ * φ⁻¹).toLinearMap - 1) η → RaisesDegreeAtMost D.A n η → D.ResidueClassShape M a u ε n η
def AuxiliaryStatementEleven : Prop := ∀ (l : ℕ) [Fact l.Prime] (O R R₀ : Type) [CommRing O] [Algebra ℤ_[l] O] [Ring R] [Algebra O R] [Ring R₀] [Algebra (ZMod l) R₀] (D : CoefficientRingDerivationData l O R R₀) (G : Type) [Group G] (a : G → ℤ) (u : G → Fin 4 → ℤ) (η : G → R₀ →ₗ[ZMod l] R₀) (ε : ZMod l) (M n : ℕ), ε ≠ 0 → 1 ≤ M →
  (∀ g g', η (g * g') = η g + η g' ∧ D.U (u (g * g')) = D.U (u g) + D.U (u g')) → (∀ w : Fin 4 → ℤ, ∃ g, D.U (u g) = D.U w) → (∀ g, RaisesDegreeAtMost D.A n (η g)) →
  (∀ g, ¬ (l : ℤ) ∣ ∑ i, u g i → D.ResidueClassShape M (a g) (u g) ε n (η g)) → (∀ c : ZMod l, ∃ γ, D.GG M γ ∧ D.IsResidueClassAtDepth M (γ.toLinearMap - 1) (c • D.hd)) →
  (∀ g, η g = 0) ∨ 1 ≤ n ∧ ∃ γ f, D.GG M γ ∧ D.IsResidueClassAtDepth M (γ.toLinearMap - 1) f ∧ ∀ g, RaisesDegreeAtMost D.A (n - 1) (η g + ε • (D.dd (a g) (u g) * f - f * D.dd (a g) (u g)))
def ThmO : Prop := ∀ (l : ℕ) [Fact l.Prime] (O R R₀ : Type) [CommRing O] [Algebra ℤ_[l] O] [Ring R] [Algebra O R] [Ring R₀] [Algebra (ZMod l) R₀] (D : CoefficientRingDerivationData l O R R₀) (v : ℕ), 3 ≤ v → ∀ (G : Type) [Group G] (ρ ρ' : G →* (R ≃ₐ[O] R)) (a : G → ℤ) (u : G → Fin 4 → ℤ) (η : R ≃ₐ[O] R), D.IsFirstOrderDerivationExpansion v η 1 0 →
  (∀ g, D.IsFirstOrderDerivationExpansion v (ρ g) (a g) (u g) ∧ (l : ℤ) ∣ a g - ∑ i, u g i ∧ D.GG (D.e * (2 * v + 2)) (ρ' g * (ρ g)⁻¹)) → (∀ w : Fin 4 → ℤ, ∃ g, ∀ i, (l : ℤ) ∣ u g i - w i) →
  (∀ N : ℕ, ∃ T : Finset G, ∀ g, ∃ t ∈ T, D.GG N (ρ (t⁻¹ * g)) ∧ D.GG N (ρ' (t⁻¹ * g))) →
  (∀ (N : ℕ) (H : Subgroup G), (∀ g g' : G, g * g' * g⁻¹ * g'⁻¹ ∈ H) → (∀ g : G, g ^ l ∈ H) → (∀ g, D.GG N (ρ g) → D.GG N (ρ' g) → g ∈ H) →
    ∀ g, ∃ φ γ, φ⁻¹ * g ∈ H ∧ D.GG (D.e * (v + 2)) γ ∧ ρ' φ = γ⁻¹ * ρ φ * γ) → ∃ θ, D.GG (D.e * (v + 2)) θ ∧ ∀ g, ρ' g = θ⁻¹ * ρ g * θ
def CmOf : Prop := ClassStatement₂ → AuxiliaryClassStatement
def InvariantQuotientsConstantReduction : Prop := ClassStatement₂ → ElementClassProperty → AuxiliaryClassStatement → ClassNormalForm → PadicDerivationIdentity → AuxiliaryStatementTwenty
def StOf : Prop := ClassStatement₂ → FreeAlgebraHomogeneousRelation → AuxiliaryStatementEleven
def ThmOOf : Prop := ClassStatement₂ → ElementClassProperty → AuxiliaryClassStatement → AuxiliaryStatementTwenty → AuxiliaryStatementEleven → ThmO
end OuterAction₂
end G
end PadicSections
