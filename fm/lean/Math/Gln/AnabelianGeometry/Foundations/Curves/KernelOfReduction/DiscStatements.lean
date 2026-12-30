import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RankOneStatements

namespace PadicSections
namespace G
namespace V

open PadicSections.V

open B

def DiscParameterShiftIsUniformizer : Prop := ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F]
    [Algebra E F] (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → PerfectField (IsLocalRing.ResidueField O) →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (W : HPlace (IsLocalRing.ResidueField O) Fb),
    W.deg = 1 → ∀ t : F, t ∈ G.discRing2 W → IsUnif W (G.red t) →
    ∀ V : HPlace E F, V.deg = 1 → G.RedAt V W → ∀ ta : E, IsValueAtPlace V t ta →
      IsUnif V (t - algebraMap E F ta)

def OptimalConstantMultiple : Prop := ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F]
    [Algebra E F] (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → PerfectField (IsLocalRing.ResidueField O) →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (f : F), f ∈ G.A → G.A.valuation f = 1 →
    G.red f = 1 → ∃ (l c : E) (gg : F), l ≠ 0 ∧ gg ∈ G.A ∧
      algebraMap E F l * f = 1 + algebraMap E F c * gg ∧ O.valuation c < 1 ∧
      (c = 0 ∨ (G.A.valuation gg = 1 ∧
        ∀ γ : IsLocalRing.ResidueField O, G.red gg ≠ algebraMap (IsLocalRing.ResidueField O) Fb γ))

end V
end G
end PadicSections
