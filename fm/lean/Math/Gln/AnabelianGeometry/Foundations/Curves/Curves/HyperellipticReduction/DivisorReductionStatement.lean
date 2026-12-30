import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

def DivisorOfReductionEqReducedDivisor : Prop := ∀ (Om : Type u) [Field Om] [IsAlgClosed Om] (O : ValuationSubring Om)
  (fO : O[X]) (g : ℕ) (F : Type u) [Field F] [Algebra Om F] (Fb : Type u) [Field Fb]
  [Algebra (IsLocalRing.ResidueField O) Fb] (C : KCurve Om F (fO.map (algebraMap O Om)))
  (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O))),
  HasHyperellipticGoodReduction O fO g → ∀ (h : F) (p q r : O[X]), (∃ i, IsUnit (r.coeff i)) →
    (∃ i, IsUnit (p.coeff i) ∨ IsUnit (q.coeff i)) →
    h * aeval C.x (r.map (algebraMap O Om)) =
      aeval C.x (p.map (algebraMap O Om)) + aeval C.x (q.map (algebraMap O Om)) * C.y →
    let hb : Fb := (aeval Cb.x (p.map (IsLocalRing.residue O)) +
      aeval Cb.x (q.map (IsLocalRing.residue O)) * Cb.y) / aeval Cb.x (r.map (IsLocalRing.residue O))
    hb ≠ 0 ∧ ∀ (D : PadicSections.B.HDiv Om F) (Db : PadicSections.B.HDiv (IsLocalRing.ResidueField O) Fb),
      PadicSections.B.IsDivOf Om F h D → PadicSections.B.IsDivOf (IsLocalRing.ResidueField O) Fb hb Db →
      ∀ W, ∃ s : Finset (PadicSections.B.HPlace Om F), (∀ V, V ∈ s ↔ V ∈ D.support ∧ KRedPt C Cb g V W) ∧
        Db W = ∑ V ∈ s, D V

end K
end PadicSections

end
