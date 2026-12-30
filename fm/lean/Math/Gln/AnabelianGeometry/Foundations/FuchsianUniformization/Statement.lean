import Mathlib
noncomputable section
open UpperHalfPlane NumberField
open scoped MatrixGroups IntermediateField
namespace PadicSections.Fuchs
structure MeromorphicFunctionField₂ (M : Type) [Field M] [Algebra ℂ M] where
  R : Subalgebra ℂ (ℍ → ℂ)
  ι : R →ₐ[ℂ] M
  τ : R
  act : SL(2, ℝ) →* (M ≃ₐ[ℂ] M)
  d : Derivation ℂ M M
  hol : (∀ f, f ∈ R ↔ DifferentiableOn ℂ (f ∘ ofComplex) {z | 0 < z.im}) ∧ ∀ z : ℍ, τ.1 z = z
  fr : Function.Injective ι ∧ ∀ a : M, ∃ f g : R, g ≠ 0 ∧ a * ι g = ι f
  ac : ∀ (γ : SL(2, ℝ)) (f g : R), (∀ z : ℍ, g.1 (γ • z) = f.1 z) → act γ (ι f) = ι g
  de : ∀ f g : R, (∀ z : ℍ, HasDerivAt (f.1 ∘ ofComplex) (g.1 z) z) → d (ι f) = ι g
section D
variable {M : Type} [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M)
def MeromorphicFunctionField₂.HasMeromorphicValueAt (a : M) (z : ℍ) (c : ℂ) : Prop := ∃ f g : X.R, g.1 z ≠ 0 ∧ a * X.ι g = X.ι f ∧ f.1 z = c * g.1 z
def MeromorphicFunctionField₂.HasMeromorphicOrderAt (a : M) (z : ℍ) (n : ℤ) : Prop := ∃ c ≠ (0 : ℂ), X.HasMeromorphicValueAt (a / (X.ι X.τ - algebraMap ℂ M z) ^ n) z c
def MeromorphicFunctionField₂.K (Γ : Subgroup SL(2, ℝ)) : IntermediateField ℂ M := IntermediateField.fixedField (Γ.map X.act)
end D
def IsCocompactFuchsian (Γ : Subgroup SL(2, ℝ)) : Prop := (∀ C : Set ℍ, IsCompact C → {γ | γ ∈ Γ ∧ ∃ z ∈ C, γ • z ∈ C}.Finite) ∧
  ∃ C : Set ℍ, IsCompact C ∧ ∀ z : ℍ, ∃ γ ∈ Γ, γ • z ∈ C
def HasCentralStabilizer (Γ : Subgroup SL(2, ℝ)) (z : ℍ) : Prop := ∀ γ ∈ Γ, γ • z = z → γ = 1 ∨ γ = -1
def A0 : Prop := ∃ (M : Type) (_ : Field M) (_ : Algebra ℂ M), Nonempty (MeromorphicFunctionField₂ M)
def OrdersValuesRootsChainRule : Prop := ∀ (M : Type) [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M), (∀ a ≠ (0 : M), ∀ z, ∃! n, X.HasMeromorphicOrderAt a z n) ∧ (∀ a, (∀ z, ∃ c, X.HasMeromorphicValueAt a z c) → a ∈ X.ι.range) ∧
  (∀ (m : ℕ) (a : M), m ≠ 0 → (∀ z n, X.HasMeromorphicOrderAt a z n → (m : ℤ) ∣ n) → ∃ b, b ^ m = a) ∧ ∀ (γ : SL(2, ℝ)) (a : M),
    (∀ z c, X.HasMeromorphicValueAt a z c ↔ X.HasMeromorphicValueAt (X.act γ a) (γ • z) c) ∧
    X.act γ⁻¹ (X.d a) = (algebraMap ℂ M (γ 1 0 : ℝ) * X.ι X.τ + algebraMap ℂ M (γ 1 1 : ℝ)) ^ 2 * X.d (X.act γ⁻¹ a)
def NoFormsOfNegativeWeight : Prop := ∀ (f : ℍ → ℂ) (k : ℕ) (C : ℝ), DifferentiableOn ℂ (f ∘ ofComplex) {z | 0 < z.im} → k ≠ 0 → (∀ z, ‖f z‖ ^ 2 ≤ C * z.im ^ k) → f = 0
def A3 : Prop := ∀ Γ, IsCocompactFuchsian Γ → Γ.FG ∧ (∀ Γ', Subgroup.Commensurable Γ' Γ → IsCocompactFuchsian Γ') ∧ ∀ g, IsCocompactFuchsian (Γ.map (MulAut.conj g).toMonoidHom)
def B1 : Prop := ∀ (M : Type) [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) Γ, IsCocompactFuchsian Γ → (∃ t : X.K Γ, Transcendental ℂ t ∧ FiniteDimensional ℂ⟮t⟯ (X.K Γ)) ∧
  ∃ P : ℍ → ValuationSubring (X.K Γ), (∀ z a, a ∈ P z ↔ ∃ c, X.HasMeromorphicValueAt a.1 z c) ∧ (∀ z z', P z = P z' ↔ ∃ γ ∈ Γ, γ • z = z') ∧
    (∀ V, V ∈ Set.range P ↔ V ≠ ⊤ ∧ ∀ c : ℂ, algebraMap ℂ (X.K Γ) c ∈ V) ∧ ∀ z, HasCentralStabilizer Γ z → ∃ a ∈ X.K Γ, X.HasMeromorphicOrderAt a z 1
def FiniteOrderCharactersAndFieldGroup : Prop := ∀ (M : Type) [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) Γ, IsCocompactFuchsian Γ → (∀ γ, (∀ a ∈ X.K Γ, X.act γ a = a) → γ ∈ Γ ∨ -γ ∈ Γ) ∧
  ∀ χ : Γ →* ℂˣ, IsOfFinOrder χ → (∀ γ : Γ, γ.1 = -1 → χ γ = 1) → ∃ a ≠ (0 : M), ∀ γ : Γ, X.act γ.1 a = (χ γ : ℂ) • a
def FunctionFieldIsomorphismLifting : Prop := ∀ (M : Type) [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) Γ Γ' (e : X.K Γ ≃ₐ[ℂ] X.K Γ') (z z' : ℍ), IsCocompactFuchsian Γ → IsCocompactFuchsian Γ' → (∀ w, HasCentralStabilizer Γ w ∧ HasCentralStabilizer Γ' w) →
  (∀ (a : X.K Γ) c, X.HasMeromorphicValueAt a.1 z c → X.HasMeromorphicValueAt (e a).1 z' c) → ∃ g : SL(2, ℝ), g • z = z' ∧ ∀ a : X.K Γ, (e a).1 = X.act g a.1
def mt {L : Type} [Field L] (τ : L →+* ℝ) (b : 𝓞 L) (s : ℝ) (x : Fin 4 → 𝓞 L) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![τ (x 0) + τ (x 1) * s, τ b * (τ (x 2) + τ (x 3) * s); τ (x 2) - τ (x 3) * s, τ (x 0) - τ (x 1) * s]
def QuaternionCongruenceUnitsFuchsian : Prop := ∀ (L : Type) [Field L] [NumberField L] (τ : L →+* ℝ) (a b : 𝓞 L) (s : ℝ) (N : ℕ), IsTotallyReal L → s ^ 2 = τ a →
  (∀ σ : L →+* ℝ, σ ≠ τ → σ a < 0 ∧ σ b < 0) → (∀ x : Fin 4 → 𝓞 L, x 0 ^ 2 - a * x 1 ^ 2 - b * x 2 ^ 2 + a * b * x 3 ^ 2 = 0 → x = 0) → N ≠ 0 →
  ∃ Γ : Subgroup SL(2, ℝ), IsCocompactFuchsian Γ ∧ (3 ≤ N → ∀ z, HasCentralStabilizer Γ z) ∧ (∀ γ, γ ∈ Γ ↔ ∃ x, γ.1 = 1 + (N : ℝ) • mt τ b s x) ∧
    ∀ (g : SL(2, ℝ)) (c : ℝ) x, g.1 = c • mt τ b s x → Subgroup.Commensurable (Γ.map (MulAut.conj g).toMonoidHom) Γ
def FuchsianGroupExists : Prop := ∃ Γ, IsCocompactFuchsian Γ ∧ ∀ z, HasCentralStabilizer Γ z
def UnramifiedExtensionsMeromorphic : Prop := ∀ (M : Type) [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) Γ, IsCocompactFuchsian Γ → (∀ z, HasCentralStabilizer Γ z) → ∀ (E : Type) [Field E] [Algebra (X.K Γ) E], FiniteDimensional (X.K Γ) E →
  (∀ V : ValuationSubring E, (∀ c : ℂ, algebraMap (X.K Γ) E (algebraMap ℂ _ c) ∈ V) → ∀ x : E, ∃ a, V.valuation x = V.valuation (algebraMap (X.K Γ) E a)) →
  Nonempty (E →ₐ[X.K Γ] M)
def MainTheoremConjunction : Prop := A0 ∧ OrdersValuesRootsChainRule ∧ NoFormsOfNegativeWeight ∧ A3 ∧ B1 ∧ FiniteOrderCharactersAndFieldGroup ∧ FunctionFieldIsomorphismLifting ∧ QuaternionCongruenceUnitsFuchsian ∧ FuchsianGroupExists
end PadicSections.Fuchs
