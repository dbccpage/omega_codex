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

open Classical in
def DiscProductValuations : Prop := ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F]
    [Algebra E F] (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → PerfectField (IsLocalRing.ResidueField O) →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (g : ℕ)
      (P0 : Fin g → HPlace E F) (hP0 : ∀ i, (P0 i).deg = 1) (t : Fin g → F),
      Function.Injective (fun i => G.redPt2 h (P0 i) (hP0 i)) →
      (∀ i, t i ∈ G.discRing2 (G.redPt2 h (P0 i) (hP0 i))) →
      (∀ i, IsUnif (G.redPt2 h (P0 i) (hP0 i)) (G.red (t i))) → (∀ i, IsValueAtPlace (P0 i) (t i) 0) →
      ∀ (m : ℕ) (n : Fin m → ℤ) (Q : Fin m → Fin g → HPlace E F) (x : Fin m → Fin g → E)
        (m' : ℕ) (n' : Fin m' → ℤ) (A B : Fin m' → HPlace E F)
        (W : Fin m' → HPlace (IsLocalRing.ResidueField O) Fb) (u : Fin m' → F)
        (α β : Fin m' → E),
        (∀ a i, (Q a i).deg = 1) → (∀ a i, G.RedAt (Q a i) (G.redPt2 h (P0 i) (hP0 i))) →
        (∀ a i, IsValueAtPlace (Q a i) (t i) (x a i)) →
        (∀ j, (A j).deg = 1 ∧ (B j).deg = 1 ∧ G.RedAt (A j) (W j) ∧ G.RedAt (B j) (W j)) →
        (∀ j, (W j).deg = 1 ∧ u j ∈ G.discRing2 (W j) ∧ IsUnif (W j) (G.red (u j))) →
        (∀ j, IsValueAtPlace (A j) (u j) (α j) ∧ IsValueAtPlace (B j) (u j) (β j)) →
        ∀ f : F, f ≠ 0 → IsDivOf E F f (∑ a, n a • ∑ i, (Finsupp.single (Q a i) (1 : ℤ) -
          Finsupp.single (P0 i) 1) + ∑ j, n' j • (Finsupp.single (A j) (1 : ℤ) -
            Finsupp.single (B j) 1)) →
        ∀ (W' : HPlace (IsLocalRing.ResidueField O) Fb) (V : HPlace E F), G.RedAt V W' →
          V.1.valuation f = V.1.valuation
            ((∏ p : Fin m × Fin g, (1 - algebraMap E F (x p.1 p.2) * (t p.2)⁻¹) ^
                (if G.redPt2 h (P0 p.2) (hP0 p.2) = W' then n p.1 else 0)) *
              ∏ j : Fin m', (1 - algebraMap E F (α j - β j) * (u j - algebraMap E F (β j))⁻¹) ^
                (if W j = W' then n' j else 0))

end V
end G
end PadicSections
