import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.KummerCoverData

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE

def FixesRootAndConstants {K Om : Type} [Field K] [Field Om] [Algebra K Om] (p : ℕ) (y : Om) (g : Om ≃ₐ[K] Om) :
    Prop :=
  g y = y ∧ ∀ x ∈ kO Om p, g x = x

def DecompositionElementUniformPower : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk K : Type) [Field kk] [Finite kk] [CharP kk p] [Field K] [Algebra kk K],
    B.IsFunField kk K → ∀ S : Set (ValuationSubring K), S.Finite →
      S ⊆ PlacesOverSubfield (K := K) kk → ∀ (n : ℕ), 1 ≤ n → ∀ b : K, b ≠ 0 →
          ∀ (Om : Type) [Field Om] [Algebra K Om] (ep : Om → AlgebraicClosure kk) (y : Om)
            (ga : Om ≃ₐ[K] Om), CompatibleKummerGaloisData p kk K Om (Nat.card kk ^ n) b ep y ga →
          ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ w : ValuationSubring Om, w ≠ ⊤ → w.comap (algebraMap K Om) ∈ S →
            ∃ h : Om ≃ₐ[K] Om, FixesRootAndConstants p y h ∧ ∀ a, (h * ga ^ N₁) a ∈ w ↔ a ∈ w

def InertiaConjugationActsByPower : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk K : Type) [Field kk] [CharP kk p] [Field K] [Algebra kk K]
    (Om : Type) [Field Om] [Algebra K Om], IsAlgClosed Om → Algebra.IsAlgebraic K Om →
    ∀ (om : TeichmullerMapData kk p) (Q l : ℕ) (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
      (ep : Om → AlgebraicClosure kk) (y : Om) (S' : Set (ValuationSubring K)),
      l.Prime → l ≠ p →
    ∀ ka ∈ ContinuousModLCharacterSet om io ep y S', ∀ (w : ValuationSubring Om) (τ : Om ≃ₐ[K] Om) (M : ℕ),
      (∀ g : Om ≃ₐ[K] Om, FixesRootAndConstants p y g → FixesRootAndConstants p y (τ * g * τ⁻¹)) →
      (∀ a, τ a ∈ w ↔ a ∈ w) → (∀ x ∈ kO Om p, τ x = x ^ M) →
      ∀ σ : Om ≃ₐ[K] Om, FixesRootAndConstants p y σ → InO σ w → ka (τ * σ * τ⁻¹) = (M : ZMod l) * ka σ

end LFunctionModPrime
end G
end PadicSections
