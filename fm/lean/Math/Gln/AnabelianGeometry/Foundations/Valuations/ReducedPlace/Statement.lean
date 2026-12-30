import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.Inclusion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.Coordinates

noncomputable section

namespace PadicSections
namespace G

open B GenusZeroSpecialisation HR SpecialisationDatum MoebiusChainField

def ExistsPlaceWithInertiaStableValue : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ (D : Dat l a u) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)),
    Over l a (a i) W →
    ∃ Wb : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a)),
      Over l (abar u a) (abar u a i) Wb ∧
      ∀ σ ∈ twStab W, ∀ (z : AlgebraicClosure (RatFunc (ClosureResidueField u))) (Sz : Set (Option (ClosureResidueField u))),
        Chain l (abar u a) z Sz →
        ∃ (bb cb : ClosureResidueField u) (yb : MarkedLineTower l (abar u a)),
          z - algebraMap (ClosureResidueField u) _ bb ≠ 0 ∧
          (yb : AlgebraicClosure (RatFunc (ClosureResidueField u))) = 1 / (z - algebraMap (ClosureResidueField u) _ bb) ∧
          Wb.1.valuation (yb - cM l (abar u a) cb) < 1 ∧
          Wb.1.valuation (D.sp σ yb - cM l (abar u a) cb) < 1

def StableValueImpliesStableTrace : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (l n : ℕ) (a : Fin n → Option k), l.Prime →
    (l : k) ≠ 0 → 3 ≤ n → PtNorm a → ∀ (Wb : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)) (s : MarkedLineGaloisGroup l a)
      (z : AlgebraicClosure (RatFunc k)) (Sz : Set (Option k)), Chain l a z Sz →
    ∀ (bb cb : k) (yb : MarkedLineTower l a), z - algebraMap k _ bb ≠ 0 →
      (yb : AlgebraicClosure (RatFunc k)) = 1 / (z - algebraMap k _ bb) →
      Wb.1.valuation (yb - cM l a cb) < 1 → Wb.1.valuation (s yb - cM l a cb) < 1 →
      ∀ x : MarkedLineTower l a, (x : AlgebraicClosure (RatFunc k)) ∈ IntermediateField.adjoin (RatFunc k) {z} →
        (s x ∈ Wb.1 ↔ x ∈ Wb.1)

theorem existsPlaceWithInertiaStableTrace_of (hA : ExistsPlaceWithInertiaStableValue) (hB : StableValueImpliesStableTrace) : ExistsPlaceWithInertiaStableTrace := by
  intro K _ p l n a u hl hn ha hu D i W hW
  obtain ⟨Wb, hWb, hk⟩ := hA K p l n a u hl hn ha hu D i W hW
  have : IsAlgClosed (ClosureResidueField u) := GrdNineADropBasic_res_algClosed u
  refine ⟨Wb, hWb, fun σ hσ z Sz hz x hx => ?_⟩
  obtain ⟨bb, cb, yb, hne, hyb, h1, h2⟩ := hk σ hσ z Sz hz
  exact hB (ClosureResidueField u) l n (abar u a) hl (CompatibleLocalCoordinates.l_ne hl hu).1 hn (ReducedPointsNormalised.ptNorm_reduced_tuple ha hu) Wb
    (D.sp σ) z Sz hz bb cb yb hne hyb h1 h2 x hx

end G
end PadicSections
