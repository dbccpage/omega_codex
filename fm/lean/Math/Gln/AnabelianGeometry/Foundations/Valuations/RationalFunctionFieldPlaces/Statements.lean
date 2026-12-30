import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.Constants
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.ArithmeticStepStatement

noncomputable section

namespace PadicSections
namespace G
namespace ChebotarevStepInputs

open Polynomial HE LineArithmeticStep ConstantResidueUnique

def ExistsFiniteFieldExactPower : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
    ∀ k' : Subfield (RatFuncZModClosure p), (k' : Set (RatFuncZModClosure p)) ⊆ kA p →
    (∀ a : ℕ, ∃ z ∈ k', IsPrimitiveRoot z (l ^ a)) →
    ∀ w₀ ∈ kA p, ∀ w₁ : Option (RatFuncZModClosure p), (∀ w ∈ w₁, w ∈ kA p ∧ ¬ Conj p k' w₀ w) →
    ∀ n₀ : ℕ, ∃ f b s : ℕ, 1 ≤ f ∧ (∀ x ∈ kA p, x ^ (p ^ f) = x → x ∈ k') ∧
      l ^ b ∣ p ^ f - 1 ∧ ¬ l ^ (b + 1) ∣ p ^ f - 1 ∧ 1 ≤ b ∧ (l = 2 → 2 ≤ b) ∧ n₀ < l ^ b ∧
      1 ≤ s ∧ ¬ l ∣ s ∧ n₀.factorial ∣ f * s ∧ w₀ ^ ((p ^ f) ^ s) = w₀ ∧
      (∀ w ∈ w₁, w ^ ((p ^ f) ^ s) = w) ∧ (∀ w ∈ w₁, ∀ j : ℕ, w₀ ^ ((p ^ f) ^ j) ≠ w)

def ExistsFrobeniusLiftFixingField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L₀ : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p)) (t M : ℕ),
    1 ≤ M → (∀ x ∈ L₀, x ∈ kA p → x ^ (p ^ t) = x) →
    ∃ σ : RatFuncZModGaloisGroup p, (∀ z ∈ L₀, σ z = z) ∧ ∀ x : RatFuncZModClosure p, x ^ (p ^ M) = x → σ x = x ^ (p ^ t)

def ExistsAutomorphismMovingRadical : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
    ∀ (L₀ : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p))
      [FiniteDimensional (RatFunc (ZMod p)) L₀] (b : ℕ),
    Module.finrank (RatFunc (ZMod p)) L₀ < l ^ b →
    ∀ (P Q : Polynomial (kF p)) (w₀ : kF p), Q.eval w₀ ≠ 0 → ¬ l ∣ P.rootMultiplicity w₀ →
    ∀ y : RatFuncZModClosure p, y ^ (l ^ b) * Q.eval₂ (kF p).subtype (cX p) = P.eval₂ (kF p).subtype (cX p) →
    ∃ τ : RatFuncZModGaloisGroup p, (∀ z ∈ L₀, τ z = z) ∧ (∀ x ∈ kF p, τ x = x) ∧ τ y ≠ y

end ChebotarevStepInputs
end G
end PadicSections
