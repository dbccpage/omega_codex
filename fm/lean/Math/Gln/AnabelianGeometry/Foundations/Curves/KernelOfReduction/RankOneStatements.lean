import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateStatement

namespace PadicSections
namespace G
namespace V

open PadicSections.V

open B

def ReductionKernelRepAlgClosed : Prop := ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    PerfectField E → PerfectField (IsLocalRing.ResidueField O) → ClosedRk1G E O →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (g : ℕ)
      (P0 : Fin g → HPlace E F) (hP0 : ∀ i, (P0 i).deg = 1) (t : Fin g → F),
      Function.Injective (fun i => G.redPt2 h (P0 i) (hP0 i)) →
      Module.finrank (IsLocalRing.ResidueField O)
        (LSp (∑ i, Finsupp.single (G.redPt2 h (P0 i) (hP0 i)) (1 : ℤ))) = 1 →
      (∀ i, t i ∈ G.discRing2 (G.redPt2 h (P0 i) (hP0 i))) →
      (∀ i, IsUnif (G.redPt2 h (P0 i) (hP0 i)) (G.red (t i))) → (∀ i, IsValueAtPlace (P0 i) (t i) 0) →
      (G.genus : ℤ) = g →
      ∀ (hd : ∀ D ∈ DegreeZeroDivisors E F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb)
        (hp : ∀ D ∈ Prin E F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb)
        (c : PicardZero E F), G.pic0Red2 h hd hp c = 0 →
        ∃! Q : Fin g → HPlace E F, (∀ i, (Q i).deg = 1 ∧ G.RedAt (Q i) (G.redPt2 h (P0 i) (hP0 i))) ∧
          ∃ hD : (∑ i, (Finsupp.single (Q i) (1 : ℤ) - Finsupp.single (P0 i) 1)) ∈ DegreeZeroDivisors E F,
            c = DegreeZeroClass ⟨_, hD⟩

def ReductionKernelLinearEstAlgClosed : Prop := ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    PerfectField E → PerfectField (IsLocalRing.ResidueField O) → ClosedRk1G E O →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (g : ℕ)
      (P0 : Fin g → HPlace E F) (hP0 : ∀ i, (P0 i).deg = 1) (t : Fin g → F),
      Function.Injective (fun i => G.redPt2 h (P0 i) (hP0 i)) →
      Module.finrank (IsLocalRing.ResidueField O)
        (LSp (∑ i, Finsupp.single (G.redPt2 h (P0 i) (hP0 i)) (1 : ℤ))) = 1 →
      (∀ i, t i ∈ G.discRing2 (G.redPt2 h (P0 i) (hP0 i))) →
      (∀ i, IsUnif (G.redPt2 h (P0 i) (hP0 i)) (G.red (t i))) → (∀ i, IsValueAtPlace (P0 i) (t i) 0) →
      ∀ (m : ℕ) (n : Fin m → ℤ) (Q : Fin m → Fin g → HPlace E F) (x : Fin m → Fin g → E)
        (m' : ℕ) (n' : Fin m' → ℤ) (A B : Fin m' → HPlace E F)
        (W : Fin m' → HPlace (IsLocalRing.ResidueField O) Fb) (u : Fin m' → F)
        (α β : Fin m' → E) (rh : E),
        (∀ a i, (Q a i).deg = 1) → (∀ a i, G.RedAt (Q a i) (G.redPt2 h (P0 i) (hP0 i))) →
        (∀ a i, IsValueAtPlace (Q a i) (t i) (x a i)) →
        (∀ j, (A j).deg = 1 ∧ (B j).deg = 1 ∧ G.RedAt (A j) (W j) ∧ G.RedAt (B j) (W j)) →
        (∀ j, (W j).deg = 1 ∧ u j ∈ G.discRing2 (W j) ∧ IsUnif (W j) (G.red (u j))) →
        (∀ j, IsValueAtPlace (A j) (u j) (α j) ∧ IsValueAtPlace (B j) (u j) (β j)) →
        rh ≠ 0 → O.valuation rh < 1 → (∀ a i, O.valuation (x a i) ≤ O.valuation rh) →
        (∀ j, O.valuation (α j - β j) ≤ O.valuation rh) →
        (∀ j, O.valuation ((n' j : E) * (α j - β j)) ≤ O.valuation rh ^ 2) →
        (∑ a, n a • ∑ i, (Finsupp.single (Q a i) (1 : ℤ) - Finsupp.single (P0 i) 1) +
          ∑ j, n' j • (Finsupp.single (A j) (1 : ℤ) - Finsupp.single (B j) 1)) ∈ Prin E F →
        ∀ i, O.valuation (∑ a, (n a : E) * x a i) ≤ O.valuation rh ^ 2

theorem rep_ofG (h : ReductionKernelRepresentation) : ReductionKernelRepAlgClosed := by
  intro E _ O F _ _ Fb _ _ hE hR hc
  exact h E O F Fb hE hR (Or.inr hc)

theorem lin_ofG (h : ReductionKernelLinearEstimateNear) : ReductionKernelLinearEstAlgClosed := by
  intro E _ O F _ _ Fb _ _ hE hR hc
  exact h E O F Fb hE hR (Or.inr hc)

end V
end G
end PadicSections
