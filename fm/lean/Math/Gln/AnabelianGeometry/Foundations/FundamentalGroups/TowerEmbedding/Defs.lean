import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def EmbeddedLayerUnramified : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ S : Set (HPlace k L), S.Finite →
    ∀ E : IntermediateField L A, FiniteDimensional L E → IsGalois L E →
      (∃ a : ℕ, Module.finrank L E = l ^ a) → twUnramOff k L A S E →
    ∀ ι : E →+* AA, (∀ a : L, ι (algebraMap L E a) = algebraMap F AA (algebraMap L F a)) →
      FiniteDimensional F (IntermediateField.adjoin F (Set.range ι)) ∧
      IsGalois F (IntermediateField.adjoin F (Set.range ι)) ∧
      (∃ a : ℕ, Module.finrank F (IntermediateField.adjoin F (Set.range ι)) = l ^ a) ∧
      twUnramOff A F AA (ConstantPlacesOver k L A F S) (IntermediateField.adjoin F (Set.range ι))

def EmbeddedLayerLinearlyDisjoint : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA],
    IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA →
    ∀ E : IntermediateField L A, ∀ ι : E →+* AA,
      (∀ a : L, ι (algebraMap L E a) = algebraMap F AA (algebraMap L F a)) →
      ∀ (J : Type) (b : J → E), LinearIndependent L b → LinearIndependent F (fun j => ι (b j))

def UnramifiedLExtensionDescent : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ S : Set (HPlace k L), S.Finite →
    ∀ ι : twT k L A l S →+* AA,
      (∀ a : L, ι (algebraMap L _ a) = algebraMap F AA (algebraMap L F a)) →
    ∀ E : IntermediateField F AA, FiniteDimensional F E → IsGalois F E →
      (∃ a : ℕ, Module.finrank F E = l ^ a) → twUnramOff A F AA (ConstantPlacesOver k L A F S) E →
      E ≤ IntermediateField.adjoin F (Set.range ι)

end G
end PadicSections
