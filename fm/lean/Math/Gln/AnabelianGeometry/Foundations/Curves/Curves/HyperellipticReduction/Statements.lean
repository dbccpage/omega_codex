import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

def ConstantOfOneSimplePole : Prop := ∀ (K F : Type u) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (f : K[X])
  (g : ℕ) (_C : KCurve K F f), KSmooth f g → ∀ (P : PadicSections.B.HPlace K F) (h : F),
    PadicSections.B.InL (Finsupp.single P 1) h → h ∈ Set.range (algebraMap K F)

def ConstantOfGenericSimplePoles : Prop := ∀ (K F : Type u) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (f : K[X])
  (g : ℕ) (C : KCurve K F f), KSmooth f g → ∀ (a b : Fin g → K) (R : Fin g → PadicSections.B.HPlace K F),
    (∀ i, C.IsFirstChartPoint (R i) (a i) (b i)) → (∀ i, b i ≠ 0) → Function.Injective a → ∀ h : F,
      PadicSections.B.InL (∑ i, Finsupp.single (R i) 1) h → h ∈ Set.range (algebraMap K F)

def ClassReductionExists : Prop := ∀ (Om : Type u) [Field Om] [IsAlgClosed Om] (O : ValuationSubring Om)
  (fO : O[X]) (g : ℕ) (F : Type u) [Field F] [Algebra Om F] (Fb : Type u) [Field Fb]
  [Algebra (IsLocalRing.ResidueField O) Fb] (C : KCurve Om F (fO.map (algebraMap O Om)))
  (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O))),
  HasHyperellipticGoodReduction O fO g → ∃ red, KIsRed C Cb g red

def ValuationEqIntersectionSum : Prop := ∀ (Om : Type u) [Field Om] [IsAlgClosed Om] (O : ValuationSubring Om)
  (fO : O[X]) (g : ℕ) (F : Type u) [Field F] [Algebra Om F]
  (C : KCurve Om F (fO.map (algebraMap O Om))), HasHyperellipticGoodReduction O fO g →
  ∀ (h : F) (D : PadicSections.B.HDiv Om F), h ≠ 0 → S1Gauss1 O C h → PadicSections.B.IsDivOf Om F h D →
  ∀ (Q : PadicSections.B.HPlace Om F) (c : Om), Q.1.valuation (h - algebraMap Om F c) < 1 → D Q = 0 →
  ∀ e : PadicSections.B.HPlace Om F → Om, (∀ P ∈ D.support, IsCoordinateDifference O C g P Q (e P) ∨
      ((¬ ∃ d, IsCoordinateDifference O C g P Q d) ∧ e P = 1)) →
    O.valuation c = ∏ P ∈ D.support, O.valuation (e P) ^ (D P)

open Classical in
def ResidueDiscLinearization : Prop := ∀ (Om : Type u) [Field Om] [IsAlgClosed Om] (O : ValuationSubring Om)
  (fO : O[X]) (g : ℕ) (F : Type u) [Field F] [Algebra Om F] (Fb : Type u) [Field Fb]
  [Algebra (IsLocalRing.ResidueField O) Fb] (C : KCurve Om F (fO.map (algebraMap O Om)))
  (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O))),
  HasHyperellipticGoodReduction O fO g → ∀ (m : ℕ) (n : Fin m → ℤ) (A Bq : Fin m → PadicSections.B.HPlace Om F) (d : Fin m → Om)
    (rh : O), (rh : Om) ≠ 0 → IsLocalRing.residue O rh = 0 →
    DivisorClass₂ (∑ j, n j • (Finsupp.single (A j) 1 - Finsupp.single (Bq j) 1)) = 0 →
    (∀ j, IsCoordinateDifference O C g (A j) (Bq j) (d j)) →
    (∀ j, O.valuation ((n j : Om) * d j) ≤ O.valuation (rh : Om)) →
    (∀ j, O.valuation (d j) ^ 2 < O.valuation (rh : Om)) →
    ∃ hb : Fb, ∀ W : PadicSections.B.HPlace (IsLocalRing.ResidueField O) Fb, ∃ s : O,
      (s : Om) * rh = ∑ j ∈ Finset.univ.filter (fun j => KRedPt C Cb g (Bq j) W), (n j : Om) * d j ∧
      HasPrincipalPartAt Cb g W hb (IsLocalRing.residue O s)

def S1Exist : Prop := ∀ (Om : Type u) [Field Om] [IsAlgClosed Om] [CharZero Om] (O : ValuationSubring Om)
  (fO : O[X]) (g : ℕ) (F : Type u) [Field F] [Algebra Om F] (Fb : Type u) [Field Fb]
  [Algebra (IsLocalRing.ResidueField O) Fb] (C : KCurve Om F (fO.map (algebraMap O Om)))
  (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O)))
  (red : PadicSections.B.Pic Om F →+ PadicSections.B.Pic (IsLocalRing.ResidueField O) Fb),
  HasHyperellipticGoodReduction O fO g → KIsRed C Cb g red →
  ∀ R, IsGenericBasePoints O C g R → ∀ a, red a = 0 → ∃ r : O.ValueGroup, r < 1 ∧ S1NormLe O C g R a r

def S1Uniq : Prop := ∀ (Om : Type u) [Field Om] [IsAlgClosed Om] [CharZero Om] (O : ValuationSubring Om)
  (fO : O[X]) (g : ℕ) (F : Type u) [Field F] [Algebra Om F] (Fb : Type u) [Field Fb]
  [Algebra (IsLocalRing.ResidueField O) Fb] (C : KCurve Om F (fO.map (algebraMap O Om)))
  (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O)))
  (red : PadicSections.B.Pic Om F →+ PadicSections.B.Pic (IsLocalRing.ResidueField O) Fb),
  HasHyperellipticGoodReduction O fO g → KIsRed C Cb g red →
  ∀ R, IsGenericBasePoints O C g R → ∀ (P P' : Fin g → PadicSections.B.HPlace Om F) (e e' : Fin g → Om),
    (∀ i, IsCoordinateDifference O C g (P i) (R i) (e i)) → (∀ i, IsCoordinateDifference O C g (P' i) (R i) (e' i)) →
    DivisorClass₂ (∑ i, Finsupp.single (P i) 1) = DivisorClass₂ (∑ i, Finsupp.single (P' i) 1) → P = P'

def ClassNormLeDiscDifferences : Prop := ∀ (Om : Type u) [Field Om] [IsAlgClosed Om] [CharZero Om] (O : ValuationSubring Om)
  (fO : O[X]) (g : ℕ) (F : Type u) [Field F] [Algebra Om F] (Fb : Type u) [Field Fb]
  [Algebra (IsLocalRing.ResidueField O) Fb] (C : KCurve Om F (fO.map (algebraMap O Om)))
  (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O)))
  (red : PadicSections.B.Pic Om F →+ PadicSections.B.Pic (IsLocalRing.ResidueField O) Fb),
  HasHyperellipticGoodReduction O fO g → KIsRed C Cb g red →
  ∀ R, IsGenericBasePoints O C g R → ∀ (m : ℕ) (n : Fin m → ℤ) (A Bq : Fin m → PadicSections.B.HPlace Om F)
    (d : Fin m → Om) (r : O.ValueGroup), (∀ j, IsCoordinateDifference O C g (A j) (Bq j) (d j)) →
    (∀ j, O.valuation ((n j : Om) * d j) ≤ r) → (∀ j, O.valuation (d j) ^ 2 ≤ r) →
    S1NormLe O C g R (DivisorClass₂ (∑ j, n j • (Finsupp.single (A j) 1 - Finsupp.single (Bq j) 1))) r

def ReductionInjectiveOnTorsion : Prop := ∀ (Om : Type u) [Field Om] [IsAlgClosed Om] [CharZero Om] (O : ValuationSubring Om)
  (fO : O[X]) (g : ℕ) (F : Type u) [Field F] [Algebra Om F] (Fb : Type u) [Field Fb]
  [Algebra (IsLocalRing.ResidueField O) Fb] (C : KCurve Om F (fO.map (algebraMap O Om)))
  (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O)))
  (red : PadicSections.B.Pic Om F →+ PadicSections.B.Pic (IsLocalRing.ResidueField O) Fb),
  HasHyperellipticGoodReduction O fO g → KIsRed C Cb g red →
  ∀ (n : ℕ), IsUnit (n : O) → ∀ a : PadicSections.B.Pic Om F, red a = 0 → n • a = 0 → a = 0

def PicZeroDivisibleAndTorsion : Prop := ∀ (Om F : Type u) [Field Om] [IsAlgClosed Om] [CharZero Om] [Field F]
  [Algebra Om F] (f : Om[X]) (g : ℕ) (C : KCurve Om F f), KSmooth f g →
  (∀ i, IsAlgebraic ℚ (f.coeff i)) →
  (∀ n : ℕ, 1 ≤ n → ∀ a : PadicSections.B.PicardZero Om F, ∃ b, n • b = a) ∧
  ∀ n : ℕ, 1 ≤ n → ∀ a : PadicSections.B.PicardZero Om F, n • a = 0 → ∃ D : PadicSections.B.DegreeZeroDivisors Om F,
    (QuotientAddGroup.mk D : PadicSections.B.PicardZero Om F) = a ∧ ∀ V ∈ (D : PadicSections.B.HDiv Om F).support,
      (∃ x y : Om, IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y ∧ C.IsFirstChartPoint V x y) ∨
        (∃ w : Om, IsAlgebraic ℚ w ∧ C.IsSecondChartPoint g V 0 w)

end K
end PadicSections

end
