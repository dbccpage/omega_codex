import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Existence

noncomputable section

namespace PadicSections
namespace G
namespace PlaceDecompositionGroup

open GenusZeroSpecialisation HR SpecialisationDatum SpecialisationGaussData

variable {K : Type} [Field K]

def PlaceStabiliserSubgroup (l : ℕ) {n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}
    (P : Pre l a u) : Subgroup (MarkedLineGaloisGroup l a) where
  carrier := {σ | ∀ x : MarkedLineTower l a, σ x ∈ P.w ↔ x ∈ P.w}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ x => (hσ (τ x)).trans (hτ x)
  inv_mem' := fun {σ} hσ x => by
    have := hσ (σ⁻¹ x)
    rw [show σ (σ⁻¹ x) = x from AlgEquiv.apply_symm_apply σ x] at this
    exact this.symm

end PlaceDecompositionGroup

open PlaceDecompositionGroup SpecialisationGaussData SpecialisationDatum GenusZeroSpecialisation HR

def ClosedSubgroupEqTopOfIndex : Prop :=
  ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)), l.Prime →
    ∀ H : Subgroup (MarkedLineGaloisGroup l a), IsClosed (H : Set (MarkedLineGaloisGroup l a)) →
      (∀ N : Subgroup (MarkedLineGaloisGroup l a), IsOpen (N : Set (MarkedLineGaloisGroup l a)) → N.Normal → N.index = l → ¬ H ≤ N) →
      H = ⊤

def DecompositionGroupClosed : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ P : Pre l a u,
      IsClosed ((PlaceStabiliserSubgroup l P : Subgroup (MarkedLineGaloisGroup l a)) : Set (MarkedLineGaloisGroup l a))

def KummerDecompositionNotLeIndexPrime : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ P : Pre l a u,
      ∀ N : Subgroup (MarkedLineGaloisGroup l a), IsOpen (N : Set (MarkedLineGaloisGroup l a)) → N.Normal → N.index = l → ¬ PlaceStabiliserSubgroup l P ≤ N

theorem decompositionGroupEqTop_of (hP : ClosedSubgroupEqTopOfIndex) (hC : DecompositionGroupClosed) (hK : KummerDecompositionNotLeIndexPrime) : DecompositionGroupEqTop := by
  intro K _ p l n a u hl hn ha hu P σ x
  have htop := hP K l n a hl (PlaceStabiliserSubgroup l P) (hC K p l n a u hl hn ha hu P)
    (hK K p l n a u hl hn ha hu P)
  have hσ : σ ∈ PlaceStabiliserSubgroup l P := by rw [htop]; exact Subgroup.mem_top σ
  exact hσ x

end G
end PadicSections
