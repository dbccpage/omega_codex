import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace TeichmullerPowerSums

open Polynomial KummerReductionSourceData
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

local notation "𝕂" => PadicAlgCl p
local notation "kb" => AlgebraicClosure k

theorem teichmuller_one₂ (om : TeichmullerMapData k p) : om.om 1 = 1 := by
  have h0 : om.om 1 ≠ 0 := by
    obtain ⟨n, hn, h⟩ := om.root 1 one_ne_zero
    intro h1
    rw [h1, zero_pow] at h
    · exact zero_ne_one h
    · have : 2 ≤ p ^ n := (Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt)
      omega
  have h := om.mul 1 1
  rw [mul_one] at h
  have : om.om 1 * 1 = om.om 1 * om.om 1 := by rw [mul_one]; exact h
  exact (mul_left_cancel₀ h0 this).symm

theorem teichmuller_pow (om : TeichmullerMapData k p) (y : kb) (i : ℕ) : om.om (y ^ i) = om.om y ^ i := by
  induction i with
  | zero => simp [teichmuller_one₂]
  | succ i ih => rw [pow_succ, om.mul, ih, pow_succ]

theorem teichmullerMap_inj (om : TeichmullerMapData k p) {x y : kb} (h : om.om x = om.om y) : x = y :=
  om.sep x y (by rw [h, sub_self, norm_zero]; exact zero_lt_one)

theorem norm_teichmuller_le_one₄ (om : TeichmullerMapData k p) (y : kb) : ‖om.om y‖ ≤ 1 := by
  by_cases hy : y = 0
  · rw [hy, om.zero, norm_zero]; exact zero_le_one
  · obtain ⟨n, hn, h⟩ := om.root y hy
    have hn' : p ^ n - 1 ≠ 0 := by
      have : 2 ≤ p ^ n := (Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt)
      omega
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hn').mp this).le

def FrobeniusFixedRoots₂ (k : Type) [Field k] (Q : ℕ) : Finset (AlgebraicClosure k) :=
  (X ^ Q - X : (AlgebraicClosure k)[X]).roots.toFinset

theorem mem_Fz {Q : ℕ} (hQ : 1 < Q) {y : kb} : y ∈ FrobeniusFixedRoots₂ k Q ↔ y ^ Q = y := by
  rw [FrobeniusFixedRoots₂, Multiset.mem_toFinset, mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ hQ)]
  simp [sub_eq_zero]

theorem card_Fz [CharP k p] {Q : ℕ} (hQ : 1 < Q) (hpQ : p ∣ Q) : (FrobeniusFixedRoots₂ k Q).card = Q := by
  rw [FrobeniusFixedRoots₂, Multiset.toFinset_card_of_nodup (nodup_roots (galois_poly_separable p Q hpQ)),
    IsAlgClosed.card_roots_eq_natDegree, FiniteField.X_pow_card_sub_X_natDegree_eq _ hQ]

def NonzeroFrobeniusFixedRoots (k : Type) [Field k] (Q : ℕ) : Finset (AlgebraicClosure k) := (FrobeniusFixedRoots₂ k Q).erase 0

theorem mem_Fs {Q : ℕ} (hQ : 1 < Q) {y : kb} : y ∈ NonzeroFrobeniusFixedRoots k Q ↔ y ≠ 0 ∧ y ^ Q = y := by
  rw [NonzeroFrobeniusFixedRoots, Finset.mem_erase, mem_Fz hQ]

theorem card_Fs [CharP k p] {Q : ℕ} (hQ : 1 < Q) (hpQ : p ∣ Q) : (NonzeroFrobeniusFixedRoots k Q).card = Q - 1 := by
  rw [NonzeroFrobeniusFixedRoots, Finset.card_erase_of_mem ((mem_Fz hQ).mpr (zero_pow (by omega))), card_Fz hQ hpQ]

theorem pow_sub_one_eq_one_of_mem_frobeniusFixedRoots {Q : ℕ} (hQ : 1 < Q) {y : kb} (hy : y ∈ NonzeroFrobeniusFixedRoots k Q) : y ^ (Q - 1) = 1 := by
  obtain ⟨h0, h1⟩ := (mem_Fs hQ).mp hy
  have : y ^ (Q - 1) * y = 1 * y := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), h1, one_mul]
  exact mul_right_cancel₀ h0 this

theorem exists_ne_one [CharP k p] {Q : ℕ} (hQ : 1 < Q) (hpQ : p ∣ Q) {i : ℕ} (hi : ¬ (Q - 1) ∣ i) :
    ∃ w ∈ NonzeroFrobeniusFixedRoots k Q, w ^ i ≠ 1 := by
  by_contra hc
  push_neg at hc
  set d := Nat.gcd i (Q - 1)
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  have hdle : d ≤ Q - 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
  have hdne : d ≠ Q - 1 := by
    intro h; apply hi; rw [← h]; exact Nat.gcd_dvd_left _ _
  have hsub : NonzeroFrobeniusFixedRoots k Q ⊆ nthRootsFinset d (1 : kb) := by
    intro w hw
    rw [mem_nthRootsFinset hd0]
    exact pow_gcd_eq_one.mpr ⟨hc w hw, pow_sub_one_eq_one_of_mem_frobeniusFixedRoots hQ hw⟩
  have h1 := Finset.card_le_card hsub
  have h2 : (nthRootsFinset d (1 : kb)).card ≤ d := by
    rw [nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  rw [card_Fs hQ hpQ] at h1
  omega

theorem sum_teichmuller_pow [CharP k p] (om : TeichmullerMapData k p) {Q : ℕ} (hQ : 1 < Q) (hpQ : p ∣ Q) (i : ℕ) :
    ∑ y ∈ NonzeroFrobeniusFixedRoots k Q, om.om y ^ i = if (Q - 1) ∣ i then ((Q - 1 : ℕ) : 𝕂) else 0 := by
  split_ifs with hd
  · have : ∀ y ∈ NonzeroFrobeniusFixedRoots k Q, om.om y ^ i = 1 := by
      intro y hy
      obtain ⟨t, rfl⟩ := hd
      rw [← teichmuller_pow, pow_mul, pow_sub_one_eq_one_of_mem_frobeniusFixedRoots hQ hy, one_pow, teichmuller_one₂]
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_Fs hQ hpQ, nsmul_eq_mul, mul_one]
  · obtain ⟨w, hw, hwi⟩ := exists_ne_one (k := k) hQ hpQ hd
    have hw0 : w ≠ 0 := ((mem_Fs hQ).mp hw).1
    have hwQ : w ^ Q = w := ((mem_Fs hQ).mp hw).2
    have hS : ∑ y ∈ NonzeroFrobeniusFixedRoots k Q, om.om y ^ i = om.om w ^ i * ∑ y ∈ NonzeroFrobeniusFixedRoots k Q, om.om y ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun y => w⁻¹ * y) (fun y => w * y) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        obtain ⟨h0, h1⟩ := (mem_Fs hQ).mp hy
        rw [mem_Fs hQ]
        refine ⟨mul_ne_zero (inv_ne_zero hw0) h0, ?_⟩
        rw [mul_pow, inv_pow, hwQ, h1]
      · intro y hy
        obtain ⟨h0, h1⟩ := (mem_Fs hQ).mp hy
        rw [mem_Fs hQ]
        exact ⟨mul_ne_zero hw0 h0, by rw [mul_pow, hwQ, h1]⟩
      · intro y _; simp [hw0]
      · intro y _; simp [hw0]
      · intro y _
        rw [← mul_pow, ← om.mul, mul_inv_cancel_left₀ hw0]
    have hne : om.om w ^ i ≠ 1 := by
      intro h; apply hwi
      rw [← teichmuller_pow, ← teichmuller_one₂ om] at h
      exact teichmullerMap_inj om h
    have : (1 - om.om w ^ i) * ∑ y ∈ NonzeroFrobeniusFixedRoots k Q, om.om y ^ i = 0 := by
      rw [sub_mul, one_mul, ← hS, sub_self]
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hne))

end TeichmullerPowerSums
end Hzk
end G
end PadicSections
