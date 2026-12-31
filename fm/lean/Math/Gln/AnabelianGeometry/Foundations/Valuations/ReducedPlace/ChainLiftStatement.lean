import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.Statement

noncomputable section

namespace PadicSections
namespace G

open B GenusZeroSpecialisation HR SpecialisationDatum MoebiusChainField

def ChainLiftWithReducedValues : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ (D : Dat l a u)
    (zb : AlgebraicClosure (RatFunc (ClosureResidueField u))) (Sb : Set (Option (ClosureResidueField u))), Chain l (abar u a) zb Sb →
    ∃ (x : MarkedLineTower l a) (hx : x ∈ D.w), Sb.Finite ∧
      D.j (IsLocalRing.residue D.w ⟨x, hx⟩) = zb ∧
      (∀ d : ClosureResidueField u, zb ≠ algebraMap (ClosureResidueField u) _ d) ∧
      ∀ (i : Fin n) (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
        (be : Option (HE.Cl K)), Over l a be W → redPt u be = abar u a i →
        (∃ c : HE.Cl K, W.1.valuation (x - cM l a c) < 1 ∧ redPt u (some c) ∈ Sb) ∨
          1 < W.1.valuation x

end G
end PadicSections
