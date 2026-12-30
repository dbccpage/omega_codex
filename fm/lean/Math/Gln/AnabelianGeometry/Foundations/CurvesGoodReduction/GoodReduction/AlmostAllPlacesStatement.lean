import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements

noncomputable section

universe u

namespace PadicSections
namespace V

open B

def GoodRed.NoDefectBy {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F]
    [Algebra E F] {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (x : F) : Prop :=
  x ∈ G.A ∧ Transcendental (IsLocalRing.ResidueField O) (G.red x) ∧
    0 < Module.finrank (IntermediateField.adjoin E ({x} : Set F)) F ∧
    Module.finrank (IntermediateField.adjoin E ({x} : Set F)) F =
      Module.finrank
        (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red x} : Set Fb)) Fb

theorem noDefect_of_by {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u}
    [Field F] [Algebra E F] {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) {x : F} (h : G.NoDefectBy x) : G.NoDefect :=
  ⟨x, h⟩

def Api_AlmostAll6 : Prop :=
  ∀ (L : Type u) [Field L] [NumberField L] (FL : Type u) [Field FL] [Algebra L FL]
    (E : Type u) [Field E] [Algebra L E] (F : Type u) [Field F] [Algebra E F] [Algebra FL F],
    IsAlgClosed E → Algebra.IsAlgebraic L E → IsFunField L FL → IsConstantFieldExtension L FL E F →
    (∀ c : L, algebraMap FL F (algebraMap L FL c) = algebraMap E F (algebraMap L E c)) →
    (∃ V : HPlace L FL, V.deg = 1) → ∀ T : Finset FL, (0 : FL) ∉ T →
    ∃ S : Finset ℕ, ∀ O : ValuationSubring E, O ≠ ⊤ →
      ringChar (IsLocalRing.ResidueField O) ∉ S →
      ∃ (Fb : Type u) (_ : Field Fb) (_ : Algebra (IsLocalRing.ResidueField O) Fb)
        (G : GoodRed E O F Fb), (∃ x : FL, G.NoDefectBy (algebraMap FL F x)) ∧
        (∀ f ∈ T, algebraMap FL F f ∈ G.A ∧ G.A.valuation (algebraMap FL F f) = 1) ∧
        IntermediateField.adjoin (IsLocalRing.ResidueField O)
          (G.red '' (Set.range (algebraMap FL F) ∩ (G.A : Set F))) = ⊤ ∧
        ∀ B : ValuationSubring F, (∀ c : E, algebraMap E F c ∈ B ↔ c ∈ O) →
          (∀ f : FL, algebraMap FL F f ∈ B ↔ algebraMap FL F f ∈ G.A) → B = G.A

end V
end PadicSections
