import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.Statement
import Gln.AnabelianGeometry.Foundations.LocalFields.LAdicLogarithm.UltrametricEstimates
import Gln.AnabelianGeometry.Foundations.LocalFields.LAdicLogarithm.Convergence

noncomputable section

open scoped Classical
open Filter Topology

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem ultrametric_norm_pow_sub_one_le {F : Type} [NormedField F] [IsUltrametricDist F] (z : F) (hz : ‖z‖ ≤ 1)
    (k : ℕ) : ‖z ^ k - 1‖ ≤ ‖z - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ih (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz))

theorem tendsto_norm_pow_prime_pow_sub_one (l : ℕ) [Fact l.Prime] (z : PadicAlgCl l) (hz : ‖z - 1‖ < 1) :
    Tendsto (fun n : ℕ => ‖z ^ (l ^ n) - 1‖) atTop (𝓝 0) := by
  set e := ‖z - 1‖ with he
  set c := max ‖(l : PadicAlgCl l)‖ e with hcdef
  have hc : c < 1 := max_lt (PadicLogLimitConvergence.padicAlgCl_norm_prime_lt_one₅ l) hz
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (le_max_left _ _)
  have key : ∀ n : ℕ, ‖z ^ (l ^ n) - 1‖ ≤ c ^ n * e := by
    intro n
    induction n with
    | zero => simp [he]
    | succ n ih =>
      have h1 : ‖z ^ (l ^ n) - 1‖ ≤ e := ih.trans (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ hc0 hc.le))
      have h2 := PadicLogLimitEstimates.step_norm (z ^ (l ^ n)) l (h1.trans hz.le)
      rw [pow_succ, pow_mul]
      refine h2.trans (max_le ?_ ?_)
      · calc ‖(l : PadicAlgCl l)‖ * ‖z ^ l ^ n - 1‖ ≤ c * (c ^ n * e) :=
              mul_le_mul (le_max_left _ _) ih (norm_nonneg _) hc0
          _ = c ^ (n + 1) * e := by ring
      · calc ‖z ^ l ^ n - 1‖ ^ 2 = ‖z ^ l ^ n - 1‖ * ‖z ^ l ^ n - 1‖ := sq _
          _ ≤ (c ^ n * e) * c := mul_le_mul ih (h1.trans (le_max_right _ _)) (norm_nonneg _)
              (by positivity)
          _ = c ^ (n + 1) * e := by ring
  have ht : Tendsto (fun n : ℕ => c ^ n * e) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc).mul_const e
  exact squeeze_zero (fun n => norm_nonneg _) key ht

theorem exists_gt_forall_norm_pow_sub_one_le (hPw : UnitHasPowerNearOne) (l : ℕ) [Fact l.Prime] (U : Multiset (PadicAlgCl l))
    (hU : ∀ b ∈ U, ‖b‖ = 1) (δ : ℝ) (hδ : 0 < δ) (m : ℕ) :
    ∃ N : ℕ, m < N ∧ ∀ b ∈ U, ‖b ^ N - 1‖ ≤ δ := by
  have hr : ∀ b : PadicAlgCl l, ∃ r : ℕ, 0 < r ∧ (‖b‖ = 1 → ‖b ^ r - 1‖ < 1) := by
    intro b
    by_cases hb : ‖b‖ = 1
    · obtain ⟨r, hr, h⟩ := hPw l b hb; exact ⟨r, hr, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hb⟩
  choose r hr0 hr1 using hr
  set R := (U.map r).prod with hRdef
  have hR0 : 0 < R := by
    rw [hRdef, Nat.pos_iff_ne_zero]
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨b, -, hb⟩ := Multiset.mem_map.mp h
    exact (hr0 b).ne' hb
  have hz : ∀ b ∈ U, ‖b ^ R - 1‖ < 1 := by
    intro b hb
    obtain ⟨t, ht⟩ : r b ∣ R := Multiset.dvd_prod (Multiset.mem_map_of_mem r hb)
    rw [ht, pow_mul]
    refine lt_of_le_of_lt (ultrametric_norm_pow_sub_one_le _ ?_ t) (hr1 b (hU b hb))
    rw [norm_pow, hU b hb, one_pow]
  have hev : ∀ᶠ n in atTop, m ≤ n ∧ ∀ b ∈ U, ‖(b ^ R) ^ (l ^ n) - 1‖ ≤ δ := by
    refine (eventually_ge_atTop m).and ?_
    have h' : ∀ᶠ n in atTop, ∀ b ∈ U.toFinset, ‖(b ^ R) ^ (l ^ n) - 1‖ ≤ δ := by
      rw [Filter.eventually_all_finset]
      intro b hb
      have hb' := Multiset.mem_toFinset.mp hb
      exact ((tendsto_order.1 (tendsto_norm_pow_prime_pow_sub_one l _ (hz b hb'))).2 δ hδ).mono fun n h => h.le
    exact h'.mono fun n h b hb => h b (Multiset.mem_toFinset.mpr hb)
  obtain ⟨n, hmn, hn⟩ := hev.exists
  refine ⟨R * l ^ n, ?_, fun b hb => by rw [pow_mul]; exact hn b hb⟩
  have h1 : n < l ^ n := Nat.lt_pow_self (Fact.out : l.Prime).one_lt
  have h2 : l ^ n ≤ R * l ^ n := Nat.le_mul_of_pos_left _ hR0
  omega

end FunctionFieldLFunctionRoots
end G
end PadicSections
