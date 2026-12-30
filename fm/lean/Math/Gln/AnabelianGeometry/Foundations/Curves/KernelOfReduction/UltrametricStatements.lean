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

def ReductionKernelUltrametric : Prop := ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    PerfectField E → PerfectField (IsLocalRing.ResidueField O) → ClosedRk1G E O →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (g : ℕ)
      (P0 : Fin g → HPlace E F) (hP0 : ∀ i, (P0 i).deg = 1) (t : Fin g → F),
      Function.Injective (fun i => G.redPt2 h (P0 i) (hP0 i)) →
      Module.finrank (IsLocalRing.ResidueField O)
        (LSp (∑ i, Finsupp.single (G.redPt2 h (P0 i) (hP0 i)) (1 : ℤ))) = 1 →
      (∀ i, t i ∈ G.discRing2 (G.redPt2 h (P0 i) (hP0 i))) →
      (∀ i, IsUnif (G.redPt2 h (P0 i) (hP0 i)) (G.red (t i))) → (∀ i, IsValueAtPlace (P0 i) (t i) 0) →
      ∀ (Qx Qy Qz : Fin g → HPlace E F) (x y z : Fin g → E) (rh : E), (∀ i, (Qx i).deg = 1 ∧ G.RedAt (Qx i) (G.redPt2 h (P0 i) (hP0 i)) ∧ IsValueAtPlace (Qx i) (t i) (x i)) →
        (∀ i, (Qy i).deg = 1 ∧ G.RedAt (Qy i) (G.redPt2 h (P0 i) (hP0 i)) ∧ IsValueAtPlace (Qy i) (t i) (y i)) → (∀ i, (Qz i).deg = 1 ∧ G.RedAt (Qz i) (G.redPt2 h (P0 i) (hP0 i)) ∧ IsValueAtPlace (Qz i) (t i) (z i)) →
        ((∑ i, (Finsupp.single (Qz i) (1 : ℤ) - Finsupp.single (P0 i) 1)) - (∑ i, (Finsupp.single (Qx i) (1 : ℤ) - Finsupp.single (P0 i) 1)) - (∑ i, (Finsupp.single (Qy i) (1 : ℤ) - Finsupp.single (P0 i) 1))) ∈ Prin E F →
        (∀ i, O.valuation (x i) ≤ O.valuation rh) → (∀ i, O.valuation (y i) ≤ O.valuation rh) →
        ∀ i, O.valuation (z i) ≤ O.valuation rh

def ReductionKernelNoPrimeToTorsion : Prop := ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    PerfectField E → PerfectField (IsLocalRing.ResidueField O) → ClosedRk1G E O →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (g : ℕ)
      (P0 : Fin g → HPlace E F) (hP0 : ∀ i, (P0 i).deg = 1) (t : Fin g → F),
      Function.Injective (fun i => G.redPt2 h (P0 i) (hP0 i)) →
      Module.finrank (IsLocalRing.ResidueField O)
        (LSp (∑ i, Finsupp.single (G.redPt2 h (P0 i) (hP0 i)) (1 : ℤ))) = 1 →
      (∀ i, t i ∈ G.discRing2 (G.redPt2 h (P0 i) (hP0 i))) →
      (∀ i, IsUnif (G.redPt2 h (P0 i) (hP0 i)) (G.red (t i))) → (∀ i, IsValueAtPlace (P0 i) (t i) 0) →
      ∀ (Qx : Fin g → HPlace E F) (x : Fin g → E) (N : ℤ), (∀ i, (Qx i).deg = 1 ∧ G.RedAt (Qx i) (G.redPt2 h (P0 i) (hP0 i)) ∧ IsValueAtPlace (Qx i) (t i) (x i)) →
        O.valuation (N : E) = 1 → (N • (∑ i, (Finsupp.single (Qx i) (1 : ℤ) - Finsupp.single (P0 i) 1))) ∈ Prin E F → ∀ i, x i = 0

def ReductionKernelMultipleBound : Prop := ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    PerfectField E → PerfectField (IsLocalRing.ResidueField O) → ClosedRk1G E O →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (g : ℕ)
      (P0 : Fin g → HPlace E F) (hP0 : ∀ i, (P0 i).deg = 1) (t : Fin g → F),
      Function.Injective (fun i => G.redPt2 h (P0 i) (hP0 i)) →
      Module.finrank (IsLocalRing.ResidueField O)
        (LSp (∑ i, Finsupp.single (G.redPt2 h (P0 i) (hP0 i)) (1 : ℤ))) = 1 →
      (∀ i, t i ∈ G.discRing2 (G.redPt2 h (P0 i) (hP0 i))) →
      (∀ i, IsUnif (G.redPt2 h (P0 i) (hP0 i)) (G.red (t i))) → (∀ i, IsValueAtPlace (P0 i) (t i) 0) →
      ∀ (Qx Qz : Fin g → HPlace E F) (x z : Fin g → E) (m : ℤ) (rh : E), (∀ i, (Qx i).deg = 1 ∧ G.RedAt (Qx i) (G.redPt2 h (P0 i) (hP0 i)) ∧ IsValueAtPlace (Qx i) (t i) (x i)) →
        (∀ i, (Qz i).deg = 1 ∧ G.RedAt (Qz i) (G.redPt2 h (P0 i) (hP0 i)) ∧ IsValueAtPlace (Qz i) (t i) (z i)) → ((∑ i, (Finsupp.single (Qz i) (1 : ℤ) - Finsupp.single (P0 i) 1)) - m • (∑ i, (Finsupp.single (Qx i) (1 : ℤ) - Finsupp.single (P0 i) 1))) ∈ Prin E F →
        (∀ i, O.valuation (x i) ≤ O.valuation rh) →
        ∀ i, O.valuation (z i) ≤ max (O.valuation ((m : E) * rh)) (O.valuation rh ^ 2)

def ReductionKernelOtherDiscBound : Prop := ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    PerfectField E → PerfectField (IsLocalRing.ResidueField O) → ClosedRk1G E O →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (g : ℕ)
      (P0 : Fin g → HPlace E F) (hP0 : ∀ i, (P0 i).deg = 1) (t : Fin g → F),
      Function.Injective (fun i => G.redPt2 h (P0 i) (hP0 i)) →
      Module.finrank (IsLocalRing.ResidueField O)
        (LSp (∑ i, Finsupp.single (G.redPt2 h (P0 i) (hP0 i)) (1 : ℤ))) = 1 →
      (∀ i, t i ∈ G.discRing2 (G.redPt2 h (P0 i) (hP0 i))) →
      (∀ i, IsUnif (G.redPt2 h (P0 i) (hP0 i)) (G.red (t i))) → (∀ i, IsValueAtPlace (P0 i) (t i) 0) →
      ∀ (Qx : Fin g → HPlace E F) (x : Fin g → E) (P P' : HPlace E F)
        (W : HPlace (IsLocalRing.ResidueField O) Fb) (u : F) (α β : E), (∀ i, (Qx i).deg = 1 ∧ G.RedAt (Qx i) (G.redPt2 h (P0 i) (hP0 i)) ∧ IsValueAtPlace (Qx i) (t i) (x i)) →
        W.deg = 1 → (∀ i, W ≠ (G.redPt2 h (P0 i) (hP0 i))) → u ∈ G.discRing2 W → IsUnif W (G.red u) →
        P.deg = 1 → P'.deg = 1 → G.RedAt P W → G.RedAt P' W → IsValueAtPlace P u α →
        IsValueAtPlace P' u β →
        ((∑ i, (Finsupp.single (Qx i) (1 : ℤ) - Finsupp.single (P0 i) 1)) - (Finsupp.single P (1 : ℤ) - Finsupp.single P' 1)) ∈ Prin E F →
        ∀ i, O.valuation (x i) ≤ O.valuation (α - β)

def CoordBoundsOfLinearEstimate : Prop := ReductionKernelLinearEstAlgClosed → ReductionKernelUltrametric ∧ ReductionKernelNoPrimeToTorsion ∧ ReductionKernelMultipleBound

end V
end G
end PadicSections
