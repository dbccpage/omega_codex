import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.ConstantsRing

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem exists_common_frobenius_pow_fix_coeff {L : Type} [Field L] (p : ℕ) [Fact p.Prime] (q : L[X])
    (hq : ∀ i, ∃ k, 1 ≤ k ∧ q.coeff i ^ (p ^ k) = q.coeff i) :
    ∃ N, 1 ≤ N ∧ ∀ i, q.coeff i ^ (p ^ N) = q.coeff i := by
  classical
  choose k hk1 hk using hq
  refine ⟨∏ i ∈ q.support, k i, Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2
    fun i _ => by have := hk1 i; omega), fun i => ?_⟩
  by_cases hi : i ∈ q.support
  · obtain ⟨r, hr⟩ : k i ∣ ∏ j ∈ q.support, k j := Finset.dvd_prod_of_mem _ hi
    rw [hr]
    exact rc1KRing_iter p _ (k i) (hk i) r
  · rw [notMem_support_iff.1 hi]
    exact zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

theorem rc1Closed_holds : ConstantsClosedUnderRoots := by
  classical
  intro p _ E _ _ Q hQ hc γ hγ
  obtain ⟨N, hN1, hN⟩ := exists_common_frobenius_pow_fix_coeff p Q hc
  have hφ : ∀ y : E, iterateFrobenius E p N y = y ^ (p ^ N) :=
    fun y => iterateFrobenius_def (R := E) p N y
  have hmapφ : Q.map (iterateFrobenius E p N) = Q := by
    ext i; rw [coeff_map, hφ, hN]
  have hstep : ∀ y, Q.eval y = 0 → Q.eval (y ^ (p ^ N)) = 0 := by
    intro y hy
    rw [← hφ, ← hmapφ, eval_map, eval₂_at_apply, hy, map_zero]
  have horb : ∀ r, Q.eval (γ ^ (p ^ (N * r))) = 0 := by
    intro r
    induction r with
    | zero => simpa using hγ
    | succ r ih => rw [Nat.mul_succ, pow_add, pow_mul]; exact hstep _ ih
  let f : ℕ → Q.roots.toFinset := fun r => ⟨γ ^ (p ^ (N * r)), by simp [mem_roots hQ, horb r]⟩
  obtain ⟨r, s, hrs, hfe⟩ := Finite.exists_ne_map_eq_of_infinite f
  have he : γ ^ (p ^ (N * r)) = γ ^ (p ^ (N * s)) := congrArg Subtype.val hfe
  have key : ∀ r s, r < s → γ ^ (p ^ (N * r)) = γ ^ (p ^ (N * s)) →
      ∃ k, 1 ≤ k ∧ γ ^ (p ^ k) = γ := by
    intro r s hlt he
    refine ⟨N * (s - r), Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    apply (iterateFrobenius E p (N * r)).injective
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add]
    have : N * (s - r) + N * r = N * s := by rw [← Nat.mul_add]; congr 1; omega
    rw [this, ← he]
  rcases lt_or_gt_of_ne hrs with h | h
  · exact key r s h he
  · exact key s r h he.symm

end G
end PadicSections

end
