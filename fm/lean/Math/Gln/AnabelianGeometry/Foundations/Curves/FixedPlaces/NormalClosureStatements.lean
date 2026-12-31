import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.Statements

namespace PadicSections
namespace G

def FunctionFieldNormalClosure : Prop := ∀ (N : Type) [Field N] (k1 : Subfield N), IsAlgClosed k1 → B.IsFunField k1 N →
  ∀ f0 : N, Transcendental k1 f0 →
  ∃ (N' : Type) (_ : Field N') (ι : N →+* N') (T : Type) (τ : T → (N →+* N')),
    (∀ t : T, ∀ x ∈ k1, τ t x = ι x) ∧ (∀ t : T, τ t f0 = ι f0) ∧
    (∀ σ : N →+* N', (∀ x ∈ k1, σ x = ι x) → σ f0 = ι f0 → ∃ t : T, σ = τ t) ∧
    Subfield.closure (⋃ t : T, Set.range (τ t)) = ⊤ ∧
    FiniteDimensional ((Subfield.closure ((k1 : Set N) ∪ {f0})).map ι) N' ∧
    Normal ((Subfield.closure ((k1 : Set N) ∪ {f0})).map ι) N' ∧
    B.IsFunField (k1.map ι) N' ∧
    (∀ σ : N →+* N', (∀ x ∈ k1, σ x ∈ k1.map ι) → (∀ y ∈ k1.map ι, ∃ x ∈ k1, σ x = y) →
      σ f0 = ι f0 → ∃ h : N' ≃+* N', ∀ x : N, h (ι x) = σ x) ∧
    ∃ y0 : B.HPlace (k1.map ι) N', 1 < y0.1.valuation (ι f0)

def NormalExtValuationRingsConjugate : Prop := ∀ (M : Type) [Field M] (E : Subfield M), FiniteDimensional E M → Normal E M →
  ∀ W W' : ValuationSubring M, (∀ x ∈ E, x ∈ W ↔ x ∈ W') →
  ∃ g : M ≃+* M, (∀ x ∈ E, g x = x) ∧ ∀ x : M, x ∈ W ↔ g x ∈ W'

def ValuationRingExtendsAlongEmbedding : Prop :=
  (∀ (A B : Type) [Field A] [Field B] (ι : A →+* B) (V : ValuationSubring A),
    ∃ W : ValuationSubring B, ∀ x : A, ι x ∈ W ↔ x ∈ V) ∧
  ∀ (N N' : Type) [Field N] [Field N'] (k1 : Subfield N) (f0 : N), Transcendental k1 f0 →
    ∀ (ι : N →+* N') (u : N), (u = f0⁻¹ ∨ ∃ a ∈ k1, u = f0 - a) →
    ∀ W W' : ValuationSubring N', (∀ x ∈ k1, ι x ∈ W ∧ ι x ∈ W') →
    W.valuation (ι u) < 1 → W'.valuation (ι u) < 1 →
    ∀ x ∈ Subfield.closure ((k1 : Set N) ∪ {f0}), (ι x ∈ W ↔ ι x ∈ W')

def EmbeddingDeterminedBySimplePole : Prop := ∀ (N N' : Type) [Field N] [Field N'] (k1 : Subfield N), IsAlgClosed k1 →
  B.IsFunField k1 N → ∀ f0 : N, Transcendental k1 f0 →
  (∀ V : B.HPlace k1 N, 1 < V.1.valuation f0 → ∀ t : N, B.IsUnif V t → V.1.valuation (t * f0) = 1) →
  ∀ (ι : N →+* N') (T : Type) (τ : T → (N →+* N')),
    (∀ t : T, ∀ x ∈ k1, τ t x = ι x) → (∀ t : T, τ t f0 = ι f0) →
    (∀ σ : N →+* N', (∀ x ∈ k1, σ x = ι x) → σ f0 = ι f0 → ∃ t : T, σ = τ t) →
    Subfield.closure (⋃ t : T, Set.range (τ t)) = ⊤ →
    FiniteDimensional ((Subfield.closure ((k1 : Set N) ∪ {f0})).map ι) N' →
    Normal ((Subfield.closure ((k1 : Set N) ∪ {f0})).map ι) N' →
    B.IsFunField (k1.map ι) N' →
    ∀ y0 : B.HPlace (k1.map ι) N', 1 < y0.1.valuation (ι f0) →
    ∀ t t' : T, (∀ x : N, τ t x ∈ y0.1 ↔ τ t' x ∈ y0.1) → τ t = τ t'

def FixedPlaceDataPassToCompositum : Prop := ∀ (Si N : Type) [Group Si] [Field N] [MulSemiringAction Si N] (k1 : Subfield N) (l : ℕ),
  IsFixedPlaceData Si N k1 l → ∀ (N' : Type) [Field N'] (ι : N →+* N') (T : Type) (τ : T → (N →+* N'))
    (ρ : Si →* (N' ≃+* N')),
  (∀ t : T, ∀ x ∈ k1, τ t x = ι x) → (∀ (s : Si) (x : N), ρ s (ι x) = ι (s • x)) →
  (∀ (s : Si) (t : T) (x : N), ρ s (τ t x) = τ t (s • x)) →
  Subfield.closure (⋃ t : T, Set.range (τ t)) = ⊤ → B.IsFunField (k1.map ι) N' →
  @IsFixedPlaceData Si N' _ _ (MulSemiringAction.compHom N' ρ) (k1.map ι) l

end G
end PadicSections
