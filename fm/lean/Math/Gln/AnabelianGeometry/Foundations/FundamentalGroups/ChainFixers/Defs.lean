import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.NormalisedPoints
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.TrivialIntersectionStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G
namespace ChainFixerTower

open MoebiusChainField HR

variable {k : Type} [Field k]

def NormalisedPointsHypotheses (k : Type) [Field k] (p l n : ℕ) (a : Fin n → Option k) : Prop :=
  IsAlgClosed k ∧ p.Prime ∧ CharP k p ∧ (∀ x : k, ∃ m : ℕ, 1 ≤ m ∧ x ^ (p ^ m) = x) ∧
    l.Prime ∧ p ≠ l ∧ 3 ≤ n ∧ PtNorm a

def fx (l : ℕ) {n : ℕ} (a : Fin n → Option k) (z : AlgebraicClosure (RatFunc k)) :
    Subgroup (MarkedLineGaloisGroup l a) where
  carrier := {σ | ∀ hz : z ∈ (MarkedLineTower l a : IntermediateField _ _), σ ⟨z, hz⟩ = ⟨z, hz⟩}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro σ τ hσ hτ hz
    change σ (τ ⟨z, hz⟩) = _
    rw [hτ hz, hσ hz]
  inv_mem' := by
    intro σ hσ hz
    have h := hσ hz
    calc σ⁻¹ ⟨z, hz⟩ = σ⁻¹ (σ ⟨z, hz⟩) := by rw [h]
      _ = ⟨z, hz⟩ := σ.symm_apply_apply _

def ChainIndex₂ (l : ℕ) {n : ℕ} (a : Fin n → Option k) : Type :=
  {zS : AlgebraicClosure (RatFunc k) × Set (Option k) // Chain l a zS.1 zS.2}

def ChainFixer (l : ℕ) {n : ℕ} (a : Fin n → Option k) (i : ChainIndex₂ l a) : Subgroup (MarkedLineGaloisGroup l a) := fx l a i.1.1

end ChainFixerTower

open ChainFixerTower MoebiusChainField HR

def ChainMemTower : Prop :=
  ∀ (k : Type) [Field k] (p l n : ℕ) (a : Fin n → Option k), NormalisedPointsHypotheses k p l n a →
    ∀ z S, Chain l a z S → z ∈ (MarkedLineTower l a : IntermediateField _ _)

def DeckIsProL : Prop :=
  ∀ (k : Type) [Field k] (p l n : ℕ) (a : Fin n → Option k), NormalisedPointsHypotheses k p l n a → CgProL l (MarkedLineGaloisGroup l a)

def ChainFixerFreeProL : Prop :=
  ∀ (k : Type) [Field k] (p l n : ℕ) (a : Fin n → Option k), NormalisedPointsHypotheses k p l n a →
    ∀ i : ChainIndex₂ l a, IsOpen (ChainFixer l a i : Set (MarkedLineGaloisGroup l a)) ∧
      ∃ d : ℕ, 2 ≤ d ∧ ∃ x : Fin d → ChainFixer l a i, CgFreeOn l x

def ChainFixerCharacterSpan : Prop :=
  ∀ (k : Type) [Field k] (p l n : ℕ) (a : Fin n → Option k), NormalisedPointsHypotheses k p l n a →
    ∀ (j : ChainIndex₂ l a) (ch : ChainFixer l a j →* Multiplicative (ZMod l)), Continuous ch →
      ∃ (s : Finset (ChainIndex₂ l a)) (cf : ChainIndex₂ l a → ZMod l)
        (chc : ChainIndex₂ l a → (ChainFixer l a j →* Multiplicative (ZMod l))),
        (∀ c ∈ s, ChainFixer l a c ≤ ChainFixer l a j ∧ ∀ x : ChainFixer l a j, chc c x = 1 ↔ (x : MarkedLineGaloisGroup l a) ∈ ChainFixer l a c) ∧
        ∀ x : ChainFixer l a j, Multiplicative.toAdd (ch x) = ∑ c ∈ s, cf c * Multiplicative.toAdd (chc c x)

def TowerEqOfFixerTrivial : Prop :=
  ∀ (k : Type) [Field k] (p l n : ℕ) (a : Fin n → Option k), NormalisedPointsHypotheses k p l n a →
    ∀ L : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k)),
      L ≤ (MarkedLineTower l a : IntermediateField _ _) →
      (∀ σ : MarkedLineGaloisGroup l a, (∀ x : MarkedLineTower l a, (x : AlgebraicClosure (RatFunc k)) ∈ L → σ x = x) → σ = 1) →
      (MarkedLineTower l a : IntermediateField _ _) ≤ L

theorem towerLeChainFieldNormalised_of (hG : FreeOpenSubgroupsMeet) (hCi : ChainMemTower) (hPl : DeckIsProL) (hFz : ChainFixerFreeProL)
    (hKu : ChainFixerCharacterSpan) (hGa : TowerEqOfFixerTrivial) : TowerLeChainFieldNormalised := by
  intro k _ p l n a hk hp hch hfin hl hpl hn ha
  have hy : NormalisedPointsHypotheses k p l n a := ⟨hk, hp, hch, hfin, hl, hpl, hn, ha⟩
  have := isGalois_proLTower k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)
  haveI := (compact_totallyDisconnected_towerGroup k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)).1
  haveI := (compact_totallyDisconnected_towerGroup k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)).2
  have hM := hG l hl (MarkedLineGaloisGroup l a) (hPl k p l n a hy) (ChainIndex₂ l a) (ChainFixer l a)
    ⟨⟨(algebraMap (RatFunc k) _ RatFunc.X, Set.range a), Chain.base⟩, by
      ext σ
      simp only [Subgroup.mem_top, iff_true]
      intro hz
      have h := σ.commutes RatFunc.X
      exact h⟩
    (fun j => (hFz k p l n a hy j).1) (fun j => (hFz k p l n a hy j).2)
    (fun j ch hc => hKu k p l n a hy j ch hc)
  have hle : chF l a ≤ (MarkedLineTower l a : IntermediateField _ _) := by
    unfold chF
    rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨S, hz⟩
    exact hCi k p l n a hy z S hz
  refine hGa k p l n a hy (chF l a) hle ?_
  intro σ hσ
  have hmem : σ ∈ ⨅ j, ChainFixer l a j := by
    rw [Subgroup.mem_iInf]
    intro j hz
    exact hσ _ (IntermediateField.subset_adjoin _ _ ⟨j.1.2, j.2⟩)
  rw [hM] at hmem
  exact (Subgroup.mem_bot.mp hmem)

end G
end PadicSections
