import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.AlmostAllPlacesStatement

noncomputable section

universe u

namespace PadicSections
namespace K

open B V

variable {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F] [Algebra E F]
  {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

def ReductionSpan (G : GoodRed E O F Fb) (L : Submodule E F) :
    Submodule (IsLocalRing.ResidueField O) Fb :=
  Submodule.span _ (G.red '' {f : F | f ∈ L ∧ f ∈ G.A})

def RCore0_DimRed : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    IsAlgClosed E → ∀ G : GoodRed E O F Fb, G.NoDefect → ∀ L : Submodule E F,
    FiniteDimensional E L →
    Module.finrank (IsLocalRing.ResidueField O) (ReductionSpan G L) = Module.finrank E L

def RCore0_DegDrop : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    IsAlgClosed E → ∀ G : GoodRed E O F Fb, G.NoDefect → ∀ u : F, u ∈ G.A →
    Transcendental (IsLocalRing.ResidueField O) (G.red u) →
    0 < Module.finrank (IntermediateField.adjoin E ({u} : Set F)) F ∧
    Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red u} : Set Fb)) Fb ≤
      Module.finrank (IntermediateField.adjoin E ({u} : Set F)) F

end K
end PadicSections
