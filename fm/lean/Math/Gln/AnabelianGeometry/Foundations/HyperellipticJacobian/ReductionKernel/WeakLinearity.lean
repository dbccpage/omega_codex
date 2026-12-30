import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace J

universe u

open PadicSections.K in
def S1LinZ : Prop := ∀ (Om : Type u) [Field Om] [IsAlgClosed Om] [CharZero Om] (O : ValuationSubring Om)
  (fO : O[X]) (g : ℕ) (F : Type u) [Field F] [Algebra Om F] (Fb : Type u) [Field Fb]
  [Algebra (IsLocalRing.ResidueField O) Fb] (C : KCurve Om F (fO.map (algebraMap O Om)))
  (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O))),
  HasHyperellipticGoodReduction O fO g → ∀ R, IsGenericBasePoints O C g R → ∀ (P : Fin g → PadicSections.B.HPlace Om F) (e : Fin g → Om)
    (n' : ℤ), IsUnit (n' : O) → ∀ (m : ℕ) (n : Fin m → ℤ) (A Bq : Fin m → PadicSections.B.HPlace Om F)
    (d : Fin m → Om) (rh : Om), rh ≠ 0 → O.valuation rh < 1 →
    (∀ i, IsCoordinateDifference O C g (P i) (R i) (e i)) → (∀ i, O.valuation (e i) ≤ O.valuation rh) →
    (∀ j, IsCoordinateDifference O C g (A j) (Bq j) (d j)) → (∀ j, O.valuation ((n j : Om) * d j) < O.valuation rh) →
    (∀ j, O.valuation (d j) ^ 2 < O.valuation rh) →
    DivisorClass₂ (n' • ∑ i, (Finsupp.single (P i) 1 - Finsupp.single (R i) 1) +
      ∑ j, n j • (Finsupp.single (A j) 1 - Finsupp.single (Bq j) 1)) = 0 →
    ∀ i, O.valuation (e i) < O.valuation rh

end J
end PadicSections

end
