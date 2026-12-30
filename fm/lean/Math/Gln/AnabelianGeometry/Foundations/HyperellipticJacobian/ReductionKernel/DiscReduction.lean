import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Statements

noncomputable section

open Polynomial

namespace PadicSections
namespace J

universe u

open PadicSections.K

def DiscPlacesCommonReduction : Prop := ∀ (Om : Type u) [Field Om] [IsAlgClosed Om] (O : ValuationSubring Om)
  (fO : O[X]) (g : ℕ) (F : Type u) [Field F] [Algebra Om F] (Fb : Type u) [Field Fb]
  [Algebra (IsLocalRing.ResidueField O) Fb] (C : KCurve Om F (fO.map (algebraMap O Om)))
  (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O))),
  HasHyperellipticGoodReduction O fO g →
  (∀ (A B : PadicSections.B.HPlace Om F) (d : Om), IsCoordinateDifference O C g A B d →
    ∃ W, KRedPt C Cb g A W ∧ KRedPt C Cb g B W ∧ ∀ W', KRedPt C Cb g B W' → W' = W) ∧
  ∀ (B : PadicSections.B.HPlace Om F) (a b : O) (W : PadicSections.B.HPlace (IsLocalRing.ResidueField O) Fb),
    C.IsFirstChartPoint B a b → KRedPt C Cb g B W → Cb.IsFirstChartPoint W (IsLocalRing.residue O a) (IsLocalRing.residue O b)

end J
end PadicSections

end
