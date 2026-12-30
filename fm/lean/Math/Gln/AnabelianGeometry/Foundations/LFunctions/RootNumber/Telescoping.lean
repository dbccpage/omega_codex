import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.DifferenceLimit

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Filter Topology

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem tendsto_tS_div_pow_zero_of_telescoping (hF : DivisorPlaceFiniteness ka K) (pi : B.HPlace ka K → Kˣ) (S : Finset (B.HPlace ka K))
    (χ : Ide ka K →* (PadicAlgCl l)ˣ) (hχ : ∀ (k : ℕ) z, ‖((χ ^ k) z : PadicAlgCl l)‖ = 1)
    {e : ℕ} (he : 0 < e) (P : ℕ → HE.GK K → PadicAlgCl l) (hP : ∀ i t, P (i + 1) t = P i (t ^ l))
    (hPb : ∀ i t, ‖P i t‖ ≤ ‖(l : PadicAlgCl l)‖ ^ (2 * i))
    (hD : ∀ i, Tendsto (fun n : ℕ => (tS pi S (P i) (χ ^ (l ^ i)) (e * l ^ (n + 1)) -
      tS pi S (P (i + 1)) (χ ^ (l ^ (i + 1))) (e * l ^ n)) / (l : PadicAlgCl l) ^ (n + 1)) atTop
      (𝓝 0)) :
    Tendsto (fun n : ℕ => tS pi S (P 0) χ (e * l ^ n) / (l : PadicAlgCl l) ^ n) atTop (𝓝 0) := by
  have hl0 : 0 < l := (Fact.out : l.Prime).pos
  have hlO : (l : PadicAlgCl l) ≠ 0 := by exact_mod_cast hl0.ne'
  have hl1 := PadicLogLimitConvergence.padicAlgCl_norm_prime_lt_one₅ l
  have hlp : 0 < ‖(l : PadicAlgCl l)‖ := norm_pos_iff.2 hlO
  set L := ‖(l : PadicAlgCl l)‖ with hL
  let u : ℕ → ℕ → PadicAlgCl l := fun i m => (tS pi S (P i) (χ ^ (l ^ i)) (e * l ^ (m + 1)) -
      tS pi S (P (i + 1)) (χ ^ (l ^ (i + 1))) (e * l ^ m)) / (l : PadicAlgCl l) ^ (m + 1)
  have hub : ∀ i m, ‖u i m‖ ≤ L ^ (2 * i) := by
    intro i m
    have hst := norm_tS_sub_tS_pow_pred_le hF pi S (P i) (χ ^ (l ^ i)) (hχ _) (pow_nonneg hlp.le _) (hPb i) he
      (Nat.le_add_left 1 m)
    simp only [Nat.add_sub_cancel] at hst
    have hfun : (fun t => P i (t ^ l)) = P (i + 1) := funext fun t => (hP i t).symm
    have hch : (χ ^ (l ^ i)) ^ l = χ ^ (l ^ (i + 1)) := by rw [← pow_mul, ← pow_succ]
    rw [hfun, hch] at hst
    simp only [u]
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos hlp _)]
    exact hst.trans (le_of_eq (mul_comm _ _))
  have htel : ∀ n, tS pi S (P 0) χ (e * l ^ n) / (l : PadicAlgCl l) ^ n =
      (∑ i ∈ Finset.range n, u i (n - i - 1) / (l : PadicAlgCl l) ^ i) +
        tS pi S (P n) (χ ^ (l ^ n)) e / (l : PadicAlgCl l) ^ n := by
    intro n
    let a : ℕ → PadicAlgCl l := fun i => tS pi S (P i) (χ ^ (l ^ i)) (e * l ^ (n - i))
    have h0 : a 0 = tS pi S (P 0) χ (e * l ^ n) := by simp [a]
    have hn : a n = tS pi S (P n) (χ ^ (l ^ n)) e := by simp [a]
    have hsum := Finset.sum_range_sub' a n
    have hterm : ∀ i ∈ Finset.range n, a i - a (i + 1) =
        u i (n - i - 1) * (l : PadicAlgCl l) ^ (n - i) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
      have e2 : n - (i + 1) = k := by omega
      have e3 : n - i - 1 = k := by omega
      simp only [a, u]
      rw [e3, hk, e2, div_mul_cancel₀ _ (pow_ne_zero _ hlO)]
    rw [← h0, ← hn, ← sub_add_cancel (a 0) (a n), ← hsum, Finset.sum_congr rfl hterm,
      add_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have : (l : PadicAlgCl l) ^ n = (l : PadicAlgCl l) ^ (n - i) * (l : PadicAlgCl l) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi'.le]
    rw [this]
    field_simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨I, hI⟩ := exists_pow_lt_of_lt_one hδ0 hl1
  have hM : ∀ i, ∃ M : ℕ, ∀ m ≥ M, ‖u i m‖ < δ * L ^ i := by
    intro i
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (hD i) (δ * L ^ i) (by positivity)
    exact ⟨M, fun m hm => by simpa [dist_zero_right, u] using hM m hm⟩
  choose M hMm using hM
  refine ⟨I + (∑ i ∈ Finset.range I, M i) + 1, fun n hn => ?_⟩
  rw [dist_zero_right, htel n]
  have hLI : ∀ j ≥ I, L ^ j < δ := fun j hj =>
    (pow_le_pow_of_le_one hlp.le hl1.le hj).trans_lt hI
  have hterm : ∀ i ∈ Finset.range n, ‖u i (n - i - 1) / (l : PadicAlgCl l) ^ i‖ ≤ δ := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos hlp _)]
    by_cases hiI : i < I
    · have hMi : M i ≤ ∑ j ∈ Finset.range I, M j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_range.2 hiI)
      exact (hMm i (n - i - 1) (by omega)).le
    · refine (hub i _).trans ?_
      rw [show 2 * i = i + i by ring, pow_add]
      exact mul_le_mul_of_nonneg_right (hLI i (not_lt.1 hiI)).le (pow_nonneg hlp.le _)
  have hlast : ‖tS pi S (P n) (χ ^ (l ^ n)) e / (l : PadicAlgCl l) ^ n‖ ≤ δ := by
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos hlp _)]
    refine (norm_tS_le hF pi S (P n) _ (hχ _) (pow_nonneg hlp.le _) (hPb n) he).trans ?_
    rw [show 2 * n = n + n by ring, pow_add]
    exact mul_le_mul_of_nonneg_right (hLI n (by omega)).le (pow_nonneg hlp.le _)
  refine ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ0.le hterm) hlast)).trans_lt ?_
  rw [hδ]
  linarith

end FunctionFieldLFunctionRoots
end G
end PadicSections
