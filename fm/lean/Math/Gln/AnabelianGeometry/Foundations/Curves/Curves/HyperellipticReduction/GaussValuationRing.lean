import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

def ExistsGaussValuationRing : Prop := ∀ (Om : Type u) [Field Om] [IsAlgClosed Om] (O : ValuationSubring Om)
  (fO : O[X]) (g : ℕ) (F : Type u) [Field F] [Algebra Om F]
  (C : KCurve Om F (fO.map (algebraMap O Om))), HasHyperellipticGoodReduction O fO g →
  ∃ W : ValuationSubring F, (∀ c : Om, algebraMap Om F c ∈ W ↔ c ∈ O) ∧
    ∀ p q : O[X], (∃ i, IsUnit (p.coeff i) ∨ IsUnit (q.coeff i)) →
      W.valuation (aeval C.x (p.map (algebraMap O Om)) + aeval C.x (q.map (algebraMap O Om)) * C.y) = 1

end K
end PadicSections

end
