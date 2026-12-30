import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses

noncomputable section

namespace PadicSections
namespace G
namespace LevelZeroConjugationFacts

open HE

def DatumFieldCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (D : HE.Datum K),
    HE.Den p D → HE.EvAx p D → ((p : D.Om) = 0)

def AlgebraicConstantsFinite : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [CharP L p] (s : Finset L),
    {x | x ∈ Subfield.closure (s : Set L) ∧ ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x}.Finite

def DecompositionFixesLevelField : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (D : HE.Datum K), l.Prime → p ≠ l →
    HE.OmAx l D → HE.EvAx p D → ∀ m b : ℕ, ∃ S : Set (ValuationSubring K), S.Finite ∧
      ∀ u ∈ D.PL, HE.below u ∉ S → ∀ g ∈ HE.GLa l D m b, HE.act g u = u →
        ∀ z ∈ HE.LevelCompositumField l D m b, g • z = z

def FrobeniusOnConstantsExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ σ : HE.RatFuncZModGaloisGroup p,
    ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, σ c = c ^ p

def FiniteFieldEmbeddingsFrobenius : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A E : Type) [Field A] [Field E] [CharP A p] [CharP E p]
    (F : Subfield A) [Finite F] (φ ψ : F →+* E), ∃ a : ℕ, ∀ c : F, ψ c = φ c ^ (p ^ a)

def CompactConjugateLimit : Prop :=
  ∀ (X Y ι : Type) [TopologicalSpace X] [TopologicalSpace Y] [Group Y] [IsTopologicalGroup Y]
    [CompactSpace Y] [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (A B : ι → Set (X × Y)) (g : X) (x : Y),
    Antitone B → (∀ S, (g, x) ∈ closure (A S)) →
    (∀ S, ∃ S', ∃ U ∈ nhds g, ∀ g' x', (g', x') ∈ A S' → g' ∈ U →
      ∃ σ : Y, (g', σ⁻¹ * x' * σ) ∈ B S) →
    ∃ c : Y, ∀ S, (g, c⁻¹ * x * c) ∈ closure (B S)

end LevelZeroConjugationFacts
end G
end PadicSections

end
