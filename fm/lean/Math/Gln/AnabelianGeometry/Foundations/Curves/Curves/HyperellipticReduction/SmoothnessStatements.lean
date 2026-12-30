import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

def GoodReductionSmooth : Prop := ∀ (Om : Type u) [Field Om] [IsAlgClosed Om] (O : ValuationSubring Om)
  (fO : O[X]) (g : ℕ), HasHyperellipticGoodReduction O fO g →
    KSmooth (fO.map (algebraMap O Om)) g ∧ KSmooth (fO.map (IsLocalRing.residue O)) g

def ResidueFieldIsAlgClosed : Prop := ∀ (Om : Type u) [Field Om] [IsAlgClosed Om] (O : ValuationSubring Om),
  IsAlgClosed (IsLocalRing.ResidueField O)

end K
end PadicSections

end
