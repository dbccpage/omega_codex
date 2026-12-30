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

def DiscProductNormalization : Prop := ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F]
    [Algebra E F] (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → PerfectField (IsLocalRing.ResidueField O) →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (g : ℕ)
      (P0 : Fin g → HPlace E F) (hP0 : ∀ i, (P0 i).deg = 1),
      ∀ (m : ℕ) (n : Fin m → ℤ) (Q : Fin m → Fin g → HPlace E F)
        (m' : ℕ) (n' : Fin m' → ℤ) (A B : Fin m' → HPlace E F)
        (W : Fin m' → HPlace (IsLocalRing.ResidueField O) Fb),
        (∀ a i, (Q a i).deg = 1) → (∀ a i, G.RedAt (Q a i) (G.redPt2 h (P0 i) (hP0 i))) →
        (∀ j, (A j).deg = 1 ∧ (B j).deg = 1 ∧ G.RedAt (A j) (W j) ∧ G.RedAt (B j) (W j)) →
        ∀ f : F, f ≠ 0 → IsDivOf E F f (∑ a, n a • ∑ i, (Finsupp.single (Q a i) (1 : ℤ) -
          Finsupp.single (P0 i) 1) + ∑ j, n' j • (Finsupp.single (A j) (1 : ℤ) -
            Finsupp.single (B j) 1)) →
        ∃ K0 : E, K0 ≠ 0 ∧ algebraMap E F K0 * f ∈ G.A ∧
          G.A.valuation (algebraMap E F K0 * f) = 1 ∧ G.red (algebraMap E F K0 * f) = 1

end V
end G
end PadicSections
