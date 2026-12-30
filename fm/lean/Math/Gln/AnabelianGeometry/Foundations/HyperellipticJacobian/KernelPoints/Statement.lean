import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace J

universe u

open PadicSections.K

def S1ExistSDel : Prop := ∀ (Om : Type u) [Field Om] (O : ValuationSubring Om)
  (fO : O[X]) (g : ℕ) (F Fb : Type u) [Field F] [Algebra Om F] [Field Fb]
  [Algebra (IsLocalRing.ResidueField O) Fb]
  (C : KCurve Om F (fO.map (algebraMap O Om)))
  (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O)))
  (P R : PadicSections.B.HPlace Om F) (W : PadicSections.B.HPlace (IsLocalRing.ResidueField O) Fb),
  KRedPt C Cb g P W → KRedPt C Cb g R W → ∃ d : Om, IsCoordinateDifference O C g P R d ∧ O.valuation d < 1

def S1ExistSAt : Prop := ∀ (Om : Type u) [Field Om] (O : ValuationSubring Om)
  (fO : O[X]) (g : ℕ) (F Fb : Type u) [Field F] [Algebra Om F] [Field Fb]
  [Algebra (IsLocalRing.ResidueField O) Fb]
  (C : KCurve Om F (fO.map (algebraMap O Om)))
  (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O)))
  (V : PadicSections.B.HPlace Om F) (W : PadicSections.B.HPlace (IsLocalRing.ResidueField O) Fb) (a b : O),
  C.IsFirstChartPoint V a b → KRedPt C Cb g V W → Cb.IsFirstChartPoint W (IsLocalRing.residue O a) (IsLocalRing.residue O b)

end J
end PadicSections

end
