import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.MoebiusCoordinate
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic

noncomputable section

namespace PadicSections
namespace G

open B GenusZeroSpecialisation HR SpecialisationDatum MoebiusChainField

def ExistsPlaceWithInertiaStableTrace : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ (D : Dat l a u) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)),
    Over l a (a i) W →
    ∃ Wb : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a)),
      Over l (abar u a) (abar u a i) Wb ∧
      ∀ σ ∈ twStab W, ∀ (z : AlgebraicClosure (RatFunc (ClosureResidueField u))) (Sz : Set (Option (ClosureResidueField u))),
        Chain l (abar u a) z Sz → ∀ x : MarkedLineTower l (abar u a),
        (x : AlgebraicClosure (RatFunc (ClosureResidueField u))) ∈ IntermediateField.adjoin (RatFunc (ClosureResidueField u)) {z} →
        (D.sp σ x ∈ Wb.1 ↔ x ∈ Wb.1)

def ChainTraceStableMemInertia : Prop :=
  ∀ (k : Type) [Field k] (p l n : ℕ) (a : Fin n → Option k), IsAlgClosed k → p.Prime →
    CharP k p → (∀ x : k, ∃ m : ℕ, 1 ≤ m ∧ x ^ (p ^ m) = x) → l.Prime → p ≠ l → 3 ≤ n → PtNorm a →
    ∀ (i : Fin n) (Wb : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)),
    Over l a (a i) Wb → ∀ s : MarkedLineGaloisGroup l a,
    (∀ (z : AlgebraicClosure (RatFunc k)) (Sz : Set (Option k)), Chain l a z Sz → ∀ x : MarkedLineTower l a,
      (x : AlgebraicClosure (RatFunc k)) ∈ IntermediateField.adjoin (RatFunc k) {z} →
      (s x ∈ Wb.1 ↔ x ∈ Wb.1)) →
    s ∈ twStab Wb

namespace ReducedPointsNormalised

theorem ptNorm_reduced_tuple {K : Type} [Field K] {p l n : ℕ} {a : Fin n → Option (HE.Cl K)}
    {u : ValuationSubring (HE.Cl K)} (ha : PtNorm a) (hu : Good p l u a) : PtNorm (abar u a) := by
  refine ⟨hu.2.2.2.2.2, fun i => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · show redPt u (a i) = _
    rw [(ha.2 i).1 h]
    simp only [redPt, dif_pos u.zero_mem]
    exact congrArg some (map_zero (IsLocalRing.residue u))
  · show redPt u (a i) = _
    rw [(ha.2 i).2.1 h]
    simp only [redPt, dif_pos u.one_mem]
    exact congrArg some (map_one (IsLocalRing.residue u))
  · show redPt u (a i) = _
    rw [(ha.2 i).2.2 h]
    rfl

end ReducedPointsNormalised

theorem specialisedInertiaLeStabiliser_of (hM : ExistsPlaceWithInertiaStableTrace) (hG : ChainTraceStableMemInertia) : SpecialisedInertiaLeStabiliser := by
  intro K _ p l n a u hl hn ha hu D i W hW
  obtain ⟨Wb, hWb, hk⟩ := hM K p l n a u hl hn ha hu D i W hW
  have : IsAlgClosed (ClosureResidueField u) := GrdNineADropBasic_res_algClosed u
  have hnb := ReducedPointsNormalised.ptNorm_reduced_tuple ha hu
  obtain ⟨-, hp, hpl, hch, hfr, -⟩ := hu
  refine ⟨Wb, hWb, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  exact hG (ClosureResidueField u) p l n (abar u a) this hp hch hfr hl hpl hn hnb i Wb hWb
    (D.sp σ) (hk σ hσ)

end G
end PadicSections
