import Gln.Functoriality.SmallRank.Curves.MoretBailly.GaloisForm
open Polynomial
noncomputable section
namespace MoretBaillyTheory
def EmbeddingDecompositionGroup₂ (F : Type) [Field F] {Fb : Type} [Field Fb] [Algebra F Fb] (k : Type) [Field k] {Ω : Type} [Field Ω]
    [Algebra k Ω] (j : Fb →+* Ω) : Set (Fb ≃ₐ[F] Fb) := {σ | ∀ z, j z ∈ Set.range (algebraMap k Ω) → σ z = z}
def MoretBaillyPopKrasner : Prop := ∀ (F : Type) [Field F] [CharZero F] (Fb : Type) [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb]
  (S : Type) [Finite S] [Nonempty S] (k : S → Type) [∀ v, NontriviallyNormedField (k v)] [∀ v, ProperSpace (k v)]
  [∀ v, Algebra F (k v)] (Ω : S → Type) [∀ v, Field (Ω v)] [∀ v, Algebra (k v) (Ω v)] (j : ∀ v, Fb →+* Ω v),
  DenseRange (fun (x : F) (v : S) => algebraMap F (k v) x) →
  (∀ v x, j v (algebraMap F Fb x) = algebraMap (k v) (Ω v) (algebraMap F (k v) x)) →
  ∀ (Γ : Type) [Group Γ] [Finite Γ] (X : Type) [Finite X] [MulAction Γ X] (φ : ArithmeticGaloisGroup F Fb →* Γ),
  (∃ T : Finset (AlgClosureRatFunc Fb), ∀ g : ArithmeticGaloisGroup F Fb, (∀ z ∈ T, g.1 z = z) → φ g = 1) →
  (∀ x y : X, ∃ h : ArithmeticGaloisGroup F Fb, Geo h.1 ∧ φ h • x = y) →
  ∀ (τ : S → F) (U : ∀ v, Set (k v)), (∀ v, IsOpen (U v)) → (∀ v, algebraMap F _ (τ v) ∈ U v) →
  ∀ (p₀ : ∀ v, PlaceOverPoint₂ (algebraMap F Fb (τ v))) (x₀ : S → X),
  (∀ v (h : ArithmeticGaloisGroup F Fb), DecOn (p₀ v) h.1 Set.univ id → φ h = 1) →
  (∀ v, ∀ σ ∈ EmbeddingDecompositionGroup₂ F (k v) (j v), ∀ g : ArithmeticGaloisGroup F Fb, DecOn (p₀ v) g.1 Set.univ σ → φ g • x₀ v = x₀ v) →
  ∃ (N : IntermediateField F Fb) (a : Fb) (p : PlaceOverPoint₂ a) (x : X), FiniteDimensional F N ∧ Normal F N ∧ a ∈ N ∧
    (∀ v, ∀ z ∈ N, j v z ∈ Set.range (algebraMap (k v) (Ω v))) ∧
    (∀ v (σ : Fb ≃ₐ[F] Fb), ∃ u ∈ U v, j v (σ a) = algebraMap _ _ u) ∧
    (∀ g : ArithmeticGaloisGroup F Fb, DecOn p g.1 N id → φ g • x = x) ∧
    ∀ v (g₀ : ArithmeticGaloisGroup F Fb) (a' : Fb) (p' : PlaceOverPoint₂ a'), (∀ z, g₀.1 z ∈ p'.O ↔ z ∈ p.O) →
      ∃ δ : ArithmeticGaloisGroup F Fb, Geo δ.1 ∧ φ δ • x₀ v = φ g₀ • x ∧ ∀ σ ∈ EmbeddingDecompositionGroup₂ F (k v) (j v), ∀ g₁ g₂ : ArithmeticGaloisGroup F Fb,
        DecOn p' g₁.1 Set.univ σ → DecOn (p₀ v) g₂.1 Set.univ σ → φ g₁ = φ δ * φ g₂ * (φ δ)⁻¹
end MoretBaillyTheory
