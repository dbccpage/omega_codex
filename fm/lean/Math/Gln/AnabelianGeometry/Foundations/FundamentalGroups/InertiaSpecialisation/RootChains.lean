import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.MoebiusCoordinate

noncomputable section

namespace PadicSections
namespace G
namespace MoebiusRootChain

open MoebiusChainField GenusZeroSpecialisation HR

variable {k : Type} [Field k]

theorem some_zero_mem_ovr_of_mem {l : ℕ} (hl : l ≠ 0) {al be : Option k} {S : Set (Option k)} (hal : al ∈ S)
    (h : al ≠ be) : some 0 ∈ ovr l al be S := by
  right
  refine ⟨0, rfl, al, hal, ?_⟩
  rw [zero_pow hl]
  cases al <;> cases be <;> simp_all [moebiusPoint]

theorem none_mem_ovr_of_mem {l : ℕ} {al be : Option k} {S : Set (Option k)} (hbe : be ∈ S)
    (h : al ≠ be) : none ∈ ovr l al be S := by
  left
  refine ⟨rfl, be, hbe, ?_⟩
  cases al <;> cases be <;> simp_all [moebiusPoint]

theorem rootChain {l n : ℕ} (hl : 0 < l) {a : Fin n → Option k} {y : AlgebraicClosure (RatFunc k)}
    {S : Set (Option k)} (hy : Chain l a y S) {al be : Option k} (hal : al ∈ S) (hbe : be ∈ S)
    (h : al ≠ be) (m : ℕ) :
    ∃ (w : AlgebraicClosure (RatFunc k)) (S' : Set (Option k)), Chain l a w S' ∧
      w ^ (l ^ (m + 1)) = moebiusCoordinate al be y ∧ some 0 ∈ S' ∧ none ∈ S' := by
  induction m with
  | zero =>
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (moebiusCoordinate al be y) hl
    exact ⟨w, _, Chain.step hy hal hbe h hw, by rw [zero_add, pow_one]; exact hw,
      some_zero_mem_ovr_of_mem hl.ne' hal h, none_mem_ovr_of_mem hbe h⟩
  | succ m ih =>
    obtain ⟨w, S', hc, hw, h0, hinf⟩ := ih
    obtain ⟨w', hw'⟩ := IsAlgClosed.exists_pow_nat_eq w hl
    have hmob : moebiusCoordinate (some (0 : k)) none w = w := by simp [moebiusCoordinate]
    refine ⟨w', _, Chain.step hc h0 hinf (by simp) (by rw [hw', hmob]), ?_,
      some_zero_mem_ovr_of_mem hl.ne' h0 (by simp), none_mem_ovr_of_mem hinf (by simp)⟩
    rw [pow_succ l (m + 1), pow_mul', hw', hw]

end MoebiusRootChain
end G
end PadicSections
