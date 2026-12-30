import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Existence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.Surjective
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.Hopfian
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Hopfian

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

def ReducedTowerGroupFreeProl : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a →
      ∃ x : Fin (n - 1) → MarkedLineGaloisGroup l (abar u a), CgFreeOn l x

def TowerGroupProlGenerated : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a →
      CgProL l (MarkedLineGaloisGroup l a) ∧ ∃ g : Fin (n - 1) → MarkedLineGaloisGroup l a,
        Dense ((Subgroup.closure (Set.range g) : Subgroup (MarkedLineGaloisGroup l a)) : Set (MarkedLineGaloisGroup l a))

theorem surjectiveReductionIsIsomorphism_of (hF : ReducedTowerGroupFreeProl) (hG : TowerGroupProlGenerated) : SurjectiveReductionIsIsomorphism := by
  intro K _ p l n a u hl hn ha hu r hrc hrs
  obtain ⟨x, hx⟩ := hF K p l n a u hl hn ha hu
  obtain ⟨hP, g, hg⟩ := hG K p l n a u hl hn ha hu
  obtain ⟨hc, htd⟩ := compact_totallyDisconnected_towerGroup (HE.Cl K) (RatFunc (HE.Cl K))
    (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)
  obtain ⟨hc', htd'⟩ := compact_totallyDisconnected_towerGroup (ClosureResidueField u) (RatFunc (ClosureResidueField u))
    (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS (abar u a))
  have : T2Space (MarkedLineGaloisGroup l (abar u a)) := t2Space_of_totallyDisconnected_group
  have hi := injective_of_proL_of_dense_closure_range l hl r hrc hrs x hx hP g hg
  obtain ⟨e, he⟩ := exists_continuousMulEquiv_of_bijective r hrc ⟨hi, hrs⟩
  exact ⟨e, funext he⟩

end G
end PadicSections
