import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.Defs
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.G.SectionDatumSenTheory

theorem summable_mul_pow_of_norm_le_one {l : ℕ} [Fact l.Prime] (b : ℕ → ℂ_[l]) (hb : ∀ n, ‖b n‖ ≤ 1) {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    Summable fun n => b n * z ^ n := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) fun n => ?_
  rw [norm_mul, norm_pow]
  calc ‖b n‖ * ‖z‖ ^ n ≤ 1 * ‖z‖ ^ n := mul_le_mul_of_nonneg_right (hb n) (pow_nonneg (norm_nonneg z) n)
    _ = ‖z‖ ^ n := one_mul _

theorem norm_tsum_mul_pow_le_one {l : ℕ} [Fact l.Prime] (b : ℕ → ℂ_[l]) (hb : ∀ n, ‖b n‖ ≤ 1) {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    ‖∑' n, b n * z ^ n‖ ≤ 1 := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun n => ?_
  rw [norm_mul, norm_pow]
  calc ‖b n‖ * ‖z‖ ^ n ≤ 1 * 1 := mul_le_mul (hb n) (pow_le_one₀ (norm_nonneg z) hz.le) (pow_nonneg (norm_nonneg z) n) zero_le_one
    _ = 1 := one_mul _

theorem finite_zeros_powerSeries_unit_disc {l : ℕ} [Fact l.Prime] (N : ℕ) : ∀ (a : ℕ → ℂ_[l]), (∀ n, ‖a n‖ ≤ 1) → ‖a N‖ = 1 → (∀ n < N, ‖a n‖ < 1) →
    {z : ℂ_[l] | ‖z‖ < 1 ∧ ∑' n, a n * z ^ n = 0}.Finite := by
  induction N with
  | zero =>
    intro a ha h0 _
    convert Set.finite_empty
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hz hs
    have e := (summable_mul_pow_of_norm_le_one a ha hz).tsum_eq_zero_add
    rw [hs, pow_zero, mul_one] at e
    have ht : ‖∑' n, a (n + 1) * z ^ (n + 1)‖ ≤ ‖z‖ := by
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg z) fun n => ?_
      rw [norm_mul, norm_pow, pow_succ]
      calc ‖a (n + 1)‖ * (‖z‖ ^ n * ‖z‖) ≤ 1 * (1 * ‖z‖) :=
            mul_le_mul (ha _) (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg z) hz.le) (norm_nonneg z))
              (mul_nonneg (pow_nonneg (norm_nonneg z) n) (norm_nonneg z)) zero_le_one
        _ = ‖z‖ := by ring
    have hne : ‖a 0‖ ≠ ‖∑' n, a (n + 1) * z ^ (n + 1)‖ := by rw [h0]; linarith
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
    rw [← e, norm_zero, h0] at this
    have h1 : (1 : ℝ) ≤ max 1 ‖∑' n, a (n + 1) * z ^ (n + 1)‖ := le_max_left _ _
    linarith
  | succ N ih =>
    intro a ha hN hlt
    by_cases hemp : {z : ℂ_[l] | ‖z‖ < 1 ∧ ∑' n, a n * z ^ n = 0} = ∅
    · rw [hemp]; exact Set.finite_empty
    obtain ⟨z0, hz0, hs0⟩ := Set.nonempty_iff_ne_empty.2 hemp
    obtain ⟨g, hgdef⟩ : ∃ g : ℕ → ℂ_[l], ∀ n, g n = ∑' i, a (n + 1 + i) * z0 ^ i := ⟨_, fun n => rfl⟩
    have hg1 : ∀ n, ‖g n‖ ≤ 1 := fun n => by rw [hgdef]; exact norm_tsum_mul_pow_le_one _ (fun i => ha _) hz0
    have hrec : ∀ n, g n = a (n + 1) + z0 * g (n + 1) := by
      intro n
      rw [hgdef n, hgdef (n + 1)]
      rw [(summable_mul_pow_of_norm_le_one _ (fun i => ha _) hz0).tsum_eq_zero_add, ← tsum_mul_left]
      congr 1
      · simp
      · congr 1; funext i; rw [show n + 1 + (i + 1) = n + 1 + 1 + i by omega]; ring
    have ha0 : a 0 = -(z0 * g 0) := by
      have e := (summable_mul_pow_of_norm_le_one a ha hz0).tsum_eq_zero_add
      rw [hs0, pow_zero, mul_one] at e
      have e2 : ∑' n, a (n + 1) * z0 ^ (n + 1) = z0 * g 0 := by
        rw [hgdef 0]
        rw [← tsum_mul_left]; congr 1; funext i; rw [show 0 + 1 + i = i + 1 by omega]; ring
      rw [e2] at e; linear_combination -e
    have hgN : ‖g N‖ = 1 := by
      rw [hrec N]
      have h2 : ‖z0 * g (N + 1)‖ < 1 := by
        rw [norm_mul]; nlinarith [hg1 (N + 1), norm_nonneg z0, norm_nonneg (g (N + 1))]
      have hne : ‖a (N + 1)‖ ≠ ‖z0 * g (N + 1)‖ := by rw [hN]; linarith
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, hN]
      exact max_eq_left h2.le
    have hgl : ∀ n < N, ‖g n‖ < 1 := by
      intro n hn
      rw [hrec n]
      have h2 : ‖z0 * g (n + 1)‖ < 1 := by
        rw [norm_mul]; nlinarith [hg1 (n + 1), norm_nonneg z0, norm_nonneg (g (n + 1))]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hlt _ (by omega)) h2)
    have hid : ∀ z : ℂ_[l], ‖z‖ < 1 → ∑' n, a n * z ^ n = (z - z0) * ∑' n, g n * z ^ n := by
      intro z hz
      have hS := summable_mul_pow_of_norm_le_one g hg1 hz
      have e1 := (summable_mul_pow_of_norm_le_one a ha hz).tsum_eq_zero_add
      have e2 := hS.tsum_eq_zero_add
      have hS2 : Summable fun n => g (n + 1) * z ^ (n + 1) := (summable_nat_add_iff (f := fun n => g n * z ^ n) 1).2 hS
      have e3 : ∑' n, a (n + 1) * z ^ (n + 1) = z * ∑' n, g n * z ^ n - z0 * ∑' n, g (n + 1) * z ^ (n + 1) := by
        rw [← tsum_mul_left, ← tsum_mul_left, ← (hS.mul_left z).tsum_sub (hS2.mul_left z0)]
        refine tsum_congr fun n => ?_
        rw [show a (n + 1) = g n - z0 * g (n + 1) by rw [hrec n]; ring]; ring
      rw [e1, e3]
      linear_combination z ^ 0 * ha0 + z0 * e2
    have hsub : {z : ℂ_[l] | ‖z‖ < 1 ∧ ∑' n, a n * z ^ n = 0} ⊆ insert z0 {z : ℂ_[l] | ‖z‖ < 1 ∧ ∑' n, g n * z ^ n = 0} := by
      rintro z ⟨hz, hs⟩
      by_cases hzz : z = z0
      · exact Or.inl hzz
      · right
        refine ⟨hz, ?_⟩
        rw [hid z hz] at hs
        exact (mul_eq_zero.1 hs).resolve_left (sub_ne_zero.2 hzz)
    exact ((ih g hg1 hgN hgl).insert z0).subset hsub
end PadicSections.G.LocalCurveModels.Q
