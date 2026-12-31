import Mathlib
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.FrobeniusExponent

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointSeriesCongruence
open HR Function Classical LabelledCurveModuli B FrattiniFrame

variable {k : Type} [Field k] {n : ℕ} (X : Cu k n)
abbrev SeparableFixedField₂ (U : Subgroup X.G) : IntermediateField X.L X.A := IntermediateField.fixedField U ⊓ separableClosure X.L X.A
def AreConjugateValuationSubrings (U : Subgroup X.G) (V V' : ValuationSubring X.A) : Prop := ∃ υ ∈ U, ∀ t, υ t ∈ V' ↔ t ∈ V
def IsPlaceOverConstants₂ (V : ValuationSubring X.A) : Prop := V ≠ ⊤ ∧ ∀ a, X.c a ∈ V
def L1 : Prop := ∀ Φ : Fa, Φ.IsValidFamily → ∀ i (U : Subgroup (Φ.X i).G), IsOpen (U : Set (Φ.X i).G) →
  letI : Algebra Φ.k (SeparableFixedField₂ (Φ.X i) U) := ((algebraMap (Φ.X i).L _).comp (algebraMap Φ.k (Φ.X i).L)).toAlgebra
  (∀ σ, σ ∈ U ↔ ∀ y ∈ SeparableFixedField₂ (Φ.X i) U, σ y = y) ∧ FiniteDimensional (Φ.X i).L (SeparableFixedField₂ (Φ.X i) U) ∧ IsFunField Φ.k (SeparableFixedField₂ (Φ.X i) U) ∧
  (∀ W : HPlace Φ.k (SeparableFixedField₂ (Φ.X i) U), ∃ V : ValuationSubring (Φ.X i).A, V.comap (algebraMap _ _) = W.1) ∧
  ∀ V V' : ValuationSubring (Φ.X i).A, V.comap (algebraMap (SeparableFixedField₂ (Φ.X i) U) _) = V'.comap (algebraMap _ _) ↔ AreConjugateValuationSubrings (Φ.X i) U V V'
def L2 : Prop := ∀ Φ : Fa, Φ.IsValidFamily → ∀ r N : ℕ, ∃ G : ℕ, ∀ i (D : Set _) (j : ℕ) (U : Subgroup (Φ.X i).G), Set.range (Φ.X i).S ⊆ D →
  D.encard ≤ Φ.n + 1 + r → LevelQuotientKernel (Φ.X i) Φ.l D j ≤ U → U.index ≤ N →
  letI : Algebra Φ.k (SeparableFixedField₂ (Φ.X i) U) := ((algebraMap (Φ.X i).L _).comp (algebraMap Φ.k (Φ.X i).L)).toAlgebra
  ∃ g' ≤ G, IsGenus Φ.k (SeparableFixedField₂ (Φ.X i) U) (g' : ℕ)
def L3 : Prop := ∀ Φ : Fa, Φ.IsValidFamily → ∀ i (U : Subgroup (Φ.X i).G), IsOpen (U : Set (Φ.X i).G) → ∀ V' V'', IsPlaceOverConstants₂ (Φ.X i) V' → IsPlaceOverConstants₂ (Φ.X i) V'' →
  ¬ AreConjugateValuationSubrings (Φ.X i) U V' V'' → ∃ χ : U →* Multiplicative (ZMod Φ.l), IsOpen (χ.ker : Set U) ∧
    (∃ σ : U, (∀ t, (σ : (Φ.X i).G) t ∈ V' ↔ t ∈ V') ∧ χ σ ≠ 1) ∧ ∀ W, IsPlaceOverConstants₂ (Φ.X i) W → ¬ AreConjugateValuationSubrings (Φ.X i) U V' W → ¬ AreConjugateValuationSubrings (Φ.X i) U V'' W →
      ∀ σ : U, (∀ t, (σ : (Φ.X i).G) t ∈ W ↔ t ∈ W) → χ σ = 1

def RamifiedCharacterFirstImplication : Prop := H0a → H0b → L3 → H2s
def RamifiedCharacterSecondImplication : Prop := H0a → H0b → H8' → H2t → L1 → L2 → K1'

end FixedPointSeriesCongruence
end G
end PadicSections
