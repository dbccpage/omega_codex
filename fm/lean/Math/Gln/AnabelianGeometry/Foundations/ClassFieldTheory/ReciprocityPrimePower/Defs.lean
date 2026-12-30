import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityLocal.LocalProduct

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {K : Type} [Field K]

def chosenClosureValuationOver (p : ℕ) (V : ValuationSubring (constantExtensionSubfield p K)) : ValuationSubring (Cl K) :=
  Classical.epsilon fun w : ValuationSubring (Cl K) => w.comap (algebraMap (constantExtensionSubfield p K) (Cl K)) = V

def valuationCharacterIndex {l : ℕ} [Fact l.Prime] (p : ℕ) (et : GK K →* (PadicAlgCl l)ˣ) (w : ValuationSubring (Cl K)) :
    (PadicAlgCl l)ˣ :=
  if h : ∃ s : GK K, s ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K) ∧
      act s (chosenClosureValuationOver p (w.comap (algebraMap (constantExtensionSubfield p K) (Cl K)))) = w then
    et (Classical.choose h) else 1

def frobeniusIndexRatio {l : ℕ} [Fact l.Prime] (p : ℕ) (et : GK K →* (PadicAlgCl l)ˣ) (ph : GK K)
    (V : ValuationSubring (constantExtensionSubfield p K)) : (PadicAlgCl l)ˣ :=
  valuationCharacterIndex p et (act ph (chosenClosureValuationOver p V)) * (valuationCharacterIndex p et (chosenClosureValuationOver p V))⁻¹

def UnramifiedCharacterTrivialOnStabilizer : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ et : GK K →* (PadicAlgCl l)ˣ, IsOpen ((et.ker : Subgroup (GK K)) : Set (GK K)) →
    (∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ i, InertAt i w → et i = 1) →
  ∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ s ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), act s w = w → et s = 1

def IndexRatioProductOverDivisorOne : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ et : GK K →* (PadicAlgCl l)ˣ, IsOpen ((et.ker : Subgroup (GK K)) : Set (GK K)) →
    (∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ i, InertAt i w → et i = 1) →
    (∃ e : ℕ, ∀ g, et g ^ (p ^ e) = 1) →
  ∀ ph : GK K, (∀ c ∈ kSet (K := K) p, ph c = c ^ Nat.card ka) →
  ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
  ∀ T : B.HPlace ka K → Finset (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)),
    (∀ x ∈ D.support, ∀ P, P ∈ T x ↔ constantExtensionPlaceOver x P.1) →
    ∏ x ∈ D.support, (∏ P ∈ T x, frobeniusIndexRatio p et ph P.1) ^ D x = 1

end FunctionFieldLFunctionRoots
end G
end PadicSections
