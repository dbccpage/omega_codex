import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Module.Basic

namespace AbsoluteGrothendieck.CurvePlaceCharts
open Metric
variable {C : Type} [NontriviallyNormedField C] {E : Type} [NormedAddCommGroup E] [NormedSpace C E]
  [IsUltrametricDist E]

theorem ultrametric_norm_add_le_of_le₄ {x y : E} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
theorem ultrametric_norm_sub_le_of_le₃ {x y : E} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact ultrametric_norm_add_le_of_le₄ hx (by rwa [norm_neg])

theorem exists_norm_le_and_eq_of_approx_linear [CompleteSpace E] (f : E → E) (κ : C) (hκ : ‖κ‖ = 1) (r : ℝ) (hr : 0 ≤ r)
    (hf : ∀ x x' : E, ‖x‖ ≤ r → ‖x'‖ ≤ r → ‖f x - f x' - κ • (x - x')‖ ≤ 1 / 2 * ‖x - x'‖)
    (h0 : ‖f 0‖ ≤ r) (b : E) (hb : ‖b‖ ≤ r) : ∃ x : E, ‖x‖ ≤ r ∧ f x = b := by
  have hk : κ ≠ 0 := by rintro rfl; simp at hκ
  have hn : ∀ v : E, ‖κ⁻¹ • v‖ = ‖v‖ := fun v => by rw [norm_smul, norm_inv, hκ, inv_one, one_mul]
  set T : E → E := fun x => x + κ⁻¹ • (b - f x) with hT
  have h1 : ∀ x x' : E, ‖x‖ ≤ r → ‖x'‖ ≤ r → ‖T x - T x'‖ ≤ 1 / 2 * ‖x - x'‖ := by
    intro x x' hx hx'
    have : T x - T x' = -(κ⁻¹ • (f x - f x' - κ • (x - x'))) := by
      simp only [hT, smul_sub, smul_smul, inv_mul_cancel₀ hk, one_smul]; abel
    rw [this, norm_neg, hn]; exact hf x x' hx hx'
  have h2 : Set.MapsTo T (closedBall 0 r) (closedBall 0 r) := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    have h3 := h1 x 0 hx (by simpa using hr)
    have h4 : ‖T 0‖ ≤ r := by
      simp only [hT, zero_add]; rw [hn]; exact ultrametric_norm_sub_le_of_le₃ hb h0
    rw [sub_zero] at h3
    have h5 := ultrametric_norm_add_le_of_le₄ (x := T x - T 0) (y := T 0) (r := r) (by linarith [norm_nonneg x]) h4
    rwa [sub_add_cancel] at h5
  have h6 : ContractingWith (1 / 2) (h2.restrict T _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have := h1 x.1 y.1 (mem_closedBall_zero_iff.1 x.2) (mem_closedBall_zero_iff.1 y.2)
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using this
  obtain ⟨x, hx, hfix, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete h2 h6
    (x := 0) (mem_closedBall_self hr) (edist_ne_top _ _)
  refine ⟨x, mem_closedBall_zero_iff.1 hx, ?_⟩
  have h7 : x + κ⁻¹ • (b - f x) = x := hfix
  rw [add_eq_left, smul_eq_zero] at h7
  rcases h7 with h | h
  · exact absurd h (inv_ne_zero hk)
  · exact (sub_eq_zero.1 h).symm

def gp_m (s : E × E → E) (a : E) : ℕ → E
  | 0 => 0
  | n + 1 => s (gp_m s a n, a)

variable {s : E × E → E} {r : ℝ}

theorem norm_apply_pair_le_of_approx_add (hr : 0 ≤ r) (h0 : s 0 = 0) (hs : ∀ p q : E × E, ‖p‖ ≤ r → ‖q‖ ≤ r →
    ‖s p - s q - ((p.1 - q.1) + (p.2 - q.2))‖ ≤ 1 / 2 * ‖p - q‖) {a b : E} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖s (a, b)‖ ≤ r := by
  have hp : ‖(a, b)‖ ≤ r := by rw [Prod.norm_def]; exact max_le ha hb
  have h1 := hs (a, b) 0 hp (by simpa using hr)
  simp only [h0, sub_zero, Prod.fst_zero, Prod.snd_zero] at h1
  have h2 := ultrametric_norm_add_le_of_le₄ (x := s (a, b) - (a + b)) (y := a + b) (r := r) (by linarith) (ultrametric_norm_add_le_of_le₄ ha hb)
  rwa [sub_add_cancel] at h2

theorem m_ball (hr : 0 ≤ r) (h0 : s 0 = 0) (hs : ∀ p q : E × E, ‖p‖ ≤ r → ‖q‖ ≤ r →
    ‖s p - s q - ((p.1 - q.1) + (p.2 - q.2))‖ ≤ 1 / 2 * ‖p - q‖) {a : E} (ha : ‖a‖ ≤ r) (n : ℕ) :
    ‖gp_m s a n‖ ≤ r := by
  induction n with
  | zero => simpa [gp_m] using hr
  | succ n ih => exact norm_apply_pair_le_of_approx_add hr h0 hs ih ha

theorem local_group_law_iterate_zero (h0 : s 0 = 0) (n : ℕ) : gp_m s 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gp_m, ih]; exact h0

theorem m_app (hr : 0 ≤ r) (h0 : s 0 = 0) (hs : ∀ p q : E × E, ‖p‖ ≤ r → ‖q‖ ≤ r →
    ‖s p - s q - ((p.1 - q.1) + (p.2 - q.2))‖ ≤ 1 / 2 * ‖p - q‖) {a a' : E} (ha : ‖a‖ ≤ r) (ha' : ‖a'‖ ≤ r)
    (n : ℕ) : ‖gp_m s a n - gp_m s a' n - n • (a - a')‖ ≤ 1 / 2 * ‖a - a'‖ := by
  induction n with
  | zero => simp [gp_m]
  | succ n ih =>
    have h1 := hs (gp_m s a n, a) (gp_m s a' n, a')
      (by rw [Prod.norm_def]; exact max_le (m_ball hr h0 hs ha n) ha)
      (by rw [Prod.norm_def]; exact max_le (m_ball hr h0 hs ha' n) ha')
    have h2 : ‖gp_m s a n - gp_m s a' n‖ ≤ ‖a - a'‖ := by
      have := ultrametric_norm_add_le_of_le₄ (r := ‖a - a'‖) (ih.trans (by linarith [norm_nonneg (a - a')]))
        (IsUltrametricDist.norm_nsmul_le (a - a') n)
      rwa [sub_add_cancel] at this
    have h3 : ‖(gp_m s a n, a) - (gp_m s a' n, a')‖ ≤ ‖a - a'‖ := by
      rw [Prod.norm_def]; exact max_le h2 le_rfl
    have h4 := ultrametric_norm_add_le_of_le₄ (r := 1 / 2 * ‖a - a'‖) (h1.trans (by linarith)) ih
    have h5 : gp_m s a (n + 1) - gp_m s a' (n + 1) - (n + 1) • (a - a') =
        s (gp_m s a n, a) - s (gp_m s a' n, a') - (gp_m s a n - gp_m s a' n + (a - a')) +
          (gp_m s a n - gp_m s a' n - n • (a - a')) := by
      rw [gp_m, gp_m, succ_nsmul]; abel
    rw [h5]; exact h4

end AbsoluteGrothendieck.CurvePlaceCharts
