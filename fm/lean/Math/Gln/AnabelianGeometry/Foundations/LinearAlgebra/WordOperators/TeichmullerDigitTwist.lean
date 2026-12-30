import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

open KummerReductionSourceData

theorem sum_digits_mul_pow_eq_mod_pow (v q : ℕ) : ∀ n, ∑ i ∈ Finset.range n, v / q ^ i % q * q ^ i = v % q ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_digits_mul_pow_eq_mod_pow v q n, Nat.mod_pow_succ]
    ring

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem teichmuller_map_pow_succ {k : Type} [Field k] (om : TeichmullerMapData k p) (x : AlgebraicClosure k) (m : ℕ) :
    om.om (x ^ (m + 1)) = om.om x ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, om.mul, ih, ← pow_succ]

theorem sm_algebraMap_mul_eq_teichmuller_pow_mul {k : Type} [Field k] [Finite k] [Algebra k K] (om : TeichmullerMapData k p)
    (S : Set (ValuationSubring K)) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 2 ≤ Nat.card k)
    (γ : k) (hγ : γ ≠ 0) (y : K) :
    sm k om S (Nat.card k ^ n) m (algebraMap k K γ * y) =
      om.om (algebraMap k (AlgebraicClosure k) γ) ^ m * sm k om S (Nat.card k ^ n) m y := by
  let _ := Fintype.ofFinite k
  have hc : Nat.card k = Fintype.card k := Nat.card_eq_fintype_card
  have hQ : 2 ≤ Nat.card k ^ n := le_trans hq (Nat.le_self_pow (by omega) _)
  have he : ((Nat.card k ^ n) ^ m - 1) / (Nat.card k ^ n - 1) = ∑ j ∈ Finset.range m, (Nat.card k ^ n) ^ j :=
    (Nat.geomSum_eq hQ m).symm
  obtain ⟨m0, rfl⟩ : ∃ m0, m = m0 + 1 := ⟨m - 1, by omega⟩
  have he0 : ((Nat.card k ^ n) ^ (m0 + 1) - 1) / (Nat.card k ^ n - 1) ≠ 0 := by
    rw [he, Finset.sum_range_succ']
    simp
  have hγe : γ ^ (((Nat.card k ^ n) ^ (m0 + 1) - 1) / (Nat.card k ^ n - 1)) = γ ^ (m0 + 1) := by
    rw [he, ← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_congr rfl (fun j _ => by rw [← pow_mul, hc, FiniteField.pow_card_pow])]
    rw [Finset.prod_const, Finset.card_range]
  unfold sm
  rw [mul_finsum_mem]
  apply finsum_mem_congr rfl
  intro x hx
  obtain ⟨hPl, -, hk, -⟩ := hx
  have hγv : algebraMap k K γ ∈ x.1 := hPl.2 γ
  have hγv' : algebraMap k K γ⁻¹ ∈ x.1 := hPl.2 γ⁻¹
  by_cases hy : y ∈ x.1
  · have hgy : algebraMap k K γ * y ∈ x.1 := mul_mem hγv hy
    have hr : resid x.1 (algebraMap k K γ * y) = resid x.1 (algebraMap k K γ) * resid x.1 y := by
      unfold resid
      rw [dif_pos hgy, dif_pos hγv, dif_pos hy, ← map_mul]
      rfl
    rw [hr, map_mul, hk, mul_pow, om.mul,
      ← map_pow (algebraMap k (AlgebraicClosure k)) γ, hγe, map_pow, teichmuller_map_pow_succ]
  · have hgy : algebraMap k K γ * y ∉ x.1 := by
      intro h
      apply hy
      have h2 := mul_mem hγv' h
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hγ, map_one, one_mul] at h2
    unfold resid
    rw [dif_neg hgy, dif_neg hy, map_zero, zero_pow he0, om.zero, mul_zero]

end WordOperatorStatements
end G
end PadicSections
