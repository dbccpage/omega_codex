import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open B HR

variable {k : Type} [Field k]

def hasValueAtValuationRing (l : ℕ) {n : ℕ} (b : Fin n → Option k) (z : MarkedLineTower l b) (W : ValuationSubring (MarkedLineTower l b)) :
    Option k → Prop
  | some c => W.valuation (z - cM l b c) < 1
  | none => 1 < W.valuation z

abbrev lineCoverFixingSubgroup (l : ℕ) {n : ℕ} (b : Fin n → Option k) (z : MarkedLineTower l b) : Subgroup (MarkedLineGaloisGroup l b) :=
  (IntermediateField.adjoin (RatFunc k) {z}).fixingSubgroup

def lineCoverTowerIso : Prop :=
  ∀ (l : ℕ) (k k1 : Type) [Field k] [Field k1], IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
  ∀ (th : k1 ≃+* k) {n n1 : ℕ} (b : Fin n → Option k) (b1 : Fin n1 → Option k1),
    PtNorm b → PtNorm b1 → ∀ z : MarkedLineTower l b,
    tM l b ∈ Subfield.closure (Set.range (cM l b) ∪ {z}) →
    (∀ j, ∃ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b),
      twOverSet k (RatFunc k) (ptS b) _ W.1 ∧ hasValueAtValuationRing l b z W.1 (Option.map th (b1 j))) →
    (∀ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b),
      twOverSet k (RatFunc k) (ptS b) _ W.1 → ∃ j, hasValueAtValuationRing l b z W.1 (Option.map th (b1 j))) →
    ∃ Th : MarkedLineTower l b1 ≃+* MarkedLineTower l b, (∀ c : k1, Th (cM l b1 c) = cM l b (th c)) ∧ Th (tM l b1) = z ∧
    ∃ Ad : MarkedLineGaloisGroup l b1 ≃ₜ* lineCoverFixingSubgroup l b z,
      (∀ (σ : MarkedLineGaloisGroup l b1) (x : MarkedLineTower l b), ((Ad σ : MarkedLineGaloisGroup l b) x) = Th (σ (Th.symm x))) ∧
      (∀ (W' : towerPlace k1 (RatFunc k1) (AlgebraicClosure (RatFunc k1)) l (ptS b1)) (j : Fin n1),
        twOverSet k1 (RatFunc k1) {V | OverPt (b1 j) V} _ W'.1 ↔
          hasValueAtValuationRing l b z (W'.1.comap Th.symm.toRingHom) (Option.map th (b1 j))) ∧
      (∀ (W' : towerPlace k1 (RatFunc k1) (AlgebraicClosure (RatFunc k1)) l (ptS b1))
        (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b)),
        W.1 = W'.1.comap Th.symm.toRingHom →
        (twOverSet k1 (RatFunc k1) (ptS b1) _ W'.1 ↔ twOverSet k (RatFunc k) (ptS b) _ W.1) ∧
        (twStab W').map Ad.toMulEquiv.toMonoidHom = (twStab W).subgroupOf (lineCoverFixingSubgroup l b z))

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
