import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace ChebotarevSmallDegreeRoots
open Polynomial

def rt (k : Type) [Field k] (N : ℕ) : Finset k := by
  classical exact ((X ^ N - X : k[X]).roots.toFinset)

theorem mem_powFixedRoots_iff {k : Type} [Field k] {N : ℕ} (hN : 1 < N) (c : k) : c ∈ rt k N ↔ c ^ N = c := by
  classical
  unfold rt
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero k hN)]
  simp [sub_eq_zero]

theorem card_powFixedRoots_le {k : Type} [Field k] {N : ℕ} (hN : 1 < N) : (rt k N).card ≤ N := by
  classical
  unfold rt
  calc _ ≤ Multiset.card (X ^ N - X : k[X]).roots := Multiset.toFinset_card_le _
    _ ≤ _ := Polynomial.card_roots' _
    _ = N := FiniteField.X_pow_card_sub_X_natDegree_eq k hN

theorem fin_of_pow {K : Type} [Field K] {N : ℕ} (hN : 1 < N) (h : ∀ y : K, y ^ N = y) : Finite K := by
  refine Set.finite_univ_iff.1 ((rt K N).finite_toSet.subset fun y _ => ?_)
  rw [Finset.mem_coe, mem_powFixedRoots_iff hN]; exact h y

theorem dvd_of_pow {K : Type} [Field K] [Fintype K] {q d n : ℕ} (hq : 2 ≤ q)
    (hc : Fintype.card K = q ^ d) (h : ∀ y : K, y ^ (q ^ n) = y) : d ∣ n := by
  have hqn : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
  have h1 : ∀ x : Kˣ, x ^ (q ^ n - 1) = 1 := fun x => by
    apply Units.ext
    push_cast
    have hx : (x : K) ≠ 0 := x.ne_zero
    have e : (x : K) ^ (q ^ n - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel hqn, h, one_mul]
    exact mul_right_cancel₀ hx e
  rw [FiniteField.forall_pow_eq_one_iff, hc] at h1
  have e := Nat.pow_sub_one_gcd_pow_sub_one q d n
  rw [Nat.gcd_eq_left h1] at e
  have hd1 : 1 ≤ q ^ d := Nat.one_le_pow _ _ (by omega)
  have hg1 : 1 ≤ q ^ Nat.gcd d n := Nat.one_le_pow _ _ (by omega)
  have e2 : q ^ d = q ^ Nat.gcd d n := by omega
  have e3 := Nat.pow_right_injective hq e2
  exact Nat.gcd_eq_left_iff_dvd.1 e3.symm

theorem card_small (k : Type) [Field k] [DecidableEq k] {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    ((Finset.Icc 1 (n / 2)).biUnion fun d => rt k (q ^ d)).card ≤ n * q ^ (n / 2) := by
  calc _ ≤ ∑ d ∈ Finset.Icc 1 (n / 2), (rt k (q ^ d)).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ Finset.Icc 1 (n / 2), q ^ (n / 2) := Finset.sum_le_sum fun d hd => by
        rw [Finset.mem_Icc] at hd
        exact (card_powFixedRoots_le (Nat.one_lt_pow (by omega) (by omega))).trans
          (Nat.pow_le_pow_right (by omega) hd.2)
    _ = (n / 2) * q ^ (n / 2) := by simp
    _ ≤ n * q ^ (n / 2) := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)

end ChebotarevSmallDegreeRoots
end G
end PadicSections
