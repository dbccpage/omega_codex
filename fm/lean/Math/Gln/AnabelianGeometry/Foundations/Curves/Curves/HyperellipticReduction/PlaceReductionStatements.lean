import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

def PlaceReductionExists : Prop := ∀ (Om : Type u) [Field Om] [IsAlgClosed Om] (O : ValuationSubring Om)
  (fO : O[X]) (g : ℕ) (F Fb : Type u) [Field F] [Algebra Om F] [Field Fb]
  [Algebra (IsLocalRing.ResidueField O) Fb]
  (C : KCurve Om F (fO.map (algebraMap O Om)))
  (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O))),
  HasHyperellipticGoodReduction O fO g → ∀ V : PadicSections.B.HPlace Om F, ∃ W, KRedPt C Cb g V W

def PlaceReductionUnique₂ : Prop := ∀ (Om : Type u) [Field Om] [IsAlgClosed Om] (O : ValuationSubring Om)
  (fO : O[X]) (g : ℕ) (F Fb : Type u) [Field F] [Algebra Om F] [Field Fb]
  [Algebra (IsLocalRing.ResidueField O) Fb]
  (C : KCurve Om F (fO.map (algebraMap O Om)))
  (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O))),
  HasHyperellipticGoodReduction O fO g → ∀ (V : PadicSections.B.HPlace Om F) (W W' : PadicSections.B.HPlace (IsLocalRing.ResidueField O) Fb),
    KRedPt C Cb g V W → KRedPt C Cb g V W' → W = W'

def OneAndYLinearIndependent : Prop := ∀ (K F : Type u) [Field K] [Field F] [Algebra K F] (f : K[X]) (g : ℕ)
  (C : KCurve K F f), KSmooth f g → ∀ a b : K[X], aeval C.x a + aeval C.x b * C.y = 0 →
    a = 0 ∧ b = 0

end K
end PadicSections

end
