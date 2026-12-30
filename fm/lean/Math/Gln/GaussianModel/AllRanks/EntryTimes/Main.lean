import Gln.GaussianModel.AllRanks.EntryTimes.InitialPart
import Gln.GaussianModel.AllRanks.EntryTimes.SmoothedBalls.ExactValues
import Gln.GaussianModel.AllRanks.EntryTimes.SmoothedBalls.Slab

namespace Grand.Entry

open Filter Real

variable (n : ℕ)

theorem eventually_before_sub_le (k : ℕ) : ∀ᶠ C : ℕ in atTop, ∀ {c : Chain n} {N : Window} (A : Atoms c N) {h R τ ε : ℝ} {φ : Test (Fin n) ℝ}
    {F : N.Point n → ℝ}, Gauged c k h → 2 ≤ R → N.size ≤ R → τ ∈ c.times N.mod → Moderate R (c.ball N τ) → N.Fits φ →
    (∀ x, (1 + ‖x.1‖) ^ C * |φ (N.point x) - F x| ≤ ε) →
    |c.before N.mod τ φ - φ 0 * τ - ∑' a, F (A.addr a) * A.age τ a| ≤ R ^ C * (φ.seminorm C * c.z + ε * h) := by
  obtain ⟨K, -, H⟩ := exists_before_sub_le n
  filter_upwards [eventually_sum_age_le n k, eventually_le_pow fun R => K * R ^ (n + n + 3) * (R ^ n * (2 * (2 * R + 1) ^ (n + n))),
    eventually_ge_atTop (n + n + 2)] with C age pow le c N A h R τ ε φ F g hR NR hτ m fits near
  have age := age A g hR NR hτ m
  have sum := summable_of_sum_le (fun a => div_nonneg (A.age_nonneg τ a) (by positivity)) age
  have bound {x ε : ℝ} (a) (l : (1 + ‖(A.addr a).1‖) ^ C * |x| ≤ ε) : ‖x * A.age τ a‖ ≤ ε * (A.age τ a / (1 + ‖(A.addr a).1‖) ^ C) := by
    have := A.age_nonneg τ a
    grw [← l, norm_mul, norm_of_nonneg this, norm_eq_abs]
    exact le_of_eq (by field_simp)
  have s₁ := (sum.mul_left _).of_norm_bounded fun a => bound a (φ.le_seminorm C (N.point (A.addr a)))
  have s₂ := (sum.mul_left _).of_norm_bounded fun a => bound a (near _)
  have h₁ := H A (by linarith) NR hτ m fits (s₁.abs.congr fun a => by simp [abs_of_nonneg (A.age_nonneg τ a)])
  have h₂ := s₂.hasSum.norm_le_of_bounded (sum.hasSum.mul_left ε) fun a => bound a (near _)
  have := c.z_nonneg
  have := φ.seminorm_nonneg (n + n + 2)
  have : 0 ≤ ε := le_trans (by positivity) (near 0)
  grw [pow R hR, φ.seminorm_mono le] at h₁
  grw [sum.tsum_le_of_sum_le age] at h₂
  rw [((s₁.hasSum.sub s₂.hasSum).congr_fun (g := fun a => F (A.addr a) * A.age τ a) fun a => by ring).tsum_eq, ← sub_add]
  exact (norm_add_le_of_le h₁ h₂).trans_eq (by ring)

theorem eventually_estimates (k : ℕ) (K : ℝ) :
    ∀ᶠ C in atTop, ∀ (c : Chain n) (h : ℝ), 0 < h → (∀ φ, |c.G φ| ≤ K * φ.gauge k * h) → Estimates c C h := by
  wlog hK : 1 ≤ K
  · exact (this n k 1 le_rfl).mono fun C H c h p l => H c h p fun φ => by have := φ.gauge_nonneg k; grw [l, not_le.1 hK]
  obtain ⟨C₀, H₀, early, moderate, age⟩ :=
    ((eventually_before_sub_le n k).and <| (eventually_early n k).and <| (eventually_moderate_le n k).and (eventually_sum_age_le n k)).exists
  obtain ⟨C₁, h₁, H₁⟩ := exists_z_le n k
  obtain ⟨C₂, h₂, H₂⟩ := exists_le_entry n
  obtain ⟨C₃, h₃, H₃⟩ := exists_entry_le_of_gauged n k
  obtain ⟨C₄, h₄, H₄⟩ := exists_sparse_of_gauged n k
  obtain ⟨C₅, h₅, H₅⟩ := exists_entry_exact n
  obtain ⟨C₆, h₆, H₆⟩ := exists_le_across n
  obtain ⟨C₇, h₇, H₇⟩ := exists_blur_sub_le n
  have ge (x : ℝ) : ∀ᶠ C : ℕ in atTop, x ≤ C := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [eventually_gt_atTop C₀, eventually_le_pow fun R => R ^ C₀ * K, ge (C₁ * K), ge C₂, ge C₃, ge (C₃ * K), ge (C₄ * K), ge C₅,
    ge (C₅ * C₄ * K), ge C₆, ge C₇, ge (2 ^ C₀ * K)] with C l₀ pow l₁ l₂ l₃ l₃' l₄ l₅ l₅' l₆ l₇ l₈ c h hh H
  have g : Gauged c k (K * h) := ⟨by positivity, fun φ => (H φ).trans_eq (by ring)⟩
  have hz := c.z_nonneg
  have pow' {R : ℝ} (hR : 2 ≤ R) : R ^ C₀ * (K * h) ≤ R ^ C * h := by grw [← mul_assoc, pow R hR]
  have half {ε : ℝ} (hε : 0 < ε) (l : C * ε ≤ 1) : ε ≤ 2⁻¹ := by nlinarith only [hε, l, l₇, h₇]
  have err {w : ℝ} {d : ℕ} (p : 0 < c.z) (w1 : 1 ≤ w) (wd : 8 * w ≤ d) : C₅ * (w / d) * (C₄ * (K * h) / c.z * c.z) ≤ C * √(w / d) * h := by
    have : w / d ≤ √(w / d) := le_sqrt_of_sq_le (pow_le_of_le_one (by positivity) (div_le_one_of_le₀ (by linarith) d.cast_nonneg) two_ne_zero)
    grw [div_mul_cancel₀ _ p.ne', ← this, ← l₅']
    linarith
  have exact {N} (A : Atoms c N) {d : ℕ} {w τ : ℝ} {a : A} (u) (p) (w1 : 1 ≤ w) (wd : 8 * w ≤ d) (ne) (l : A.time a ≤ τ) (sp : spread c τ ≤ w)
      (m : A.Misses (τ + c.z) (‖u‖ + 2 * w) 0) :=
    (H₅ A (H₄ g p) p w1 wd ne ((spread_mono c l).trans sp) (m.mono (by linarith) (by simp))).2 u l sp m
  exact
  { pos := hh
    one_le := by omega
    z_le := by grw [H₁ g, ← mul_assoc, l₁]
    le_entry A _ _ _ _ hd hw sub m m' far := by grw [← l₂]; exact H₂ A hd hw sub m m' far
    entry_le A d w τ _ hd hw wd m ent far := by
      have := posLog_nonneg (x := spread c τ / w)
      exact (H₃ A g hd hw wd m ent far).trans (add_le_add (by grw [l₃]) (by grw [← l₃']; linarith))
    early_times hR NR := ((Atoms.le_stop _ one_pos).1 le_rfl).1 ((neg_le_neg (pow' hR)).trans_lt (early (Classical.arbitrary _) g hR NR).1)
    early_spread := ((Atoms.le_stop _ one_pos).1 (le_trans (by grw [← l₈, mul_assoc]) (early (N := .int 1) (Classical.arbitrary _) g le_rfl (by simp)).1.le)).2.1
    le_time A _ a hR NR ne l := (neg_le_neg (pow' hR)).trans ((early A g hR NR).2 a ne l)
    moderate_le hR NR hτ m := (moderate g hR NR hτ m).trans (pow' hR)
    sum_age_le A _ τ hR NR hτ m s := le_trans (Finset.sum_le_sum fun a _ => by have := A.age_nonneg τ a; gcongr; simp) ((age A g hR NR hτ m s).trans (pow' hR))
    before_sub_le A R τ ε φ F hR NR hτ m fits near := by
      have : 0 ≤ ε := le_trans (by positivity) (near 0)
      have := φ.seminorm_nonneg C
      grw [H₀ A (ε := ε) g hR NR hτ m fits fun x => le_trans (by gcongr; simp) (near x), φ.seminorm_mono l₀.le, ← pow R hR, mul_assoc (R ^ C₀), mul_add K,
        mul_left_comm ε, ← le_mul_of_one_le_left (b := _ * c.z) (by positivity) hK]
    entry_even A _ _ _ _ u p w1 wd ne l sp m := by
      obtain H | H := exact A u p w1 wd ne l sp m
      · exact min_le_of_right_le (le_add_of_le_of_nonneg (by grw [← l₅, H]) (by positivity))
      · exact min_le_of_left_le (by grw [← err p w1 wd, ← H, ← le_max_left])
    single_le_entry A _ _ _ _ u p w1 wd ne l sp m := by
      obtain H | H := exact A u p w1 wd ne l sp m
      · exact min_le_of_right_le (le_add_of_le_of_nonneg (by grw [← l₅, H]) (by positivity))
      · exact min_le_of_left_le (by grw [← err p w1 wd, ← H, ← le_max_right])
    entry_le_single A _ _ _ p w1 wd ne sp m := by grw [(H₅ A (H₄ g p) p w1 wd ne sp m).1, err p w1 wd]
    single_le hw := single_le hw _
    le_across A ε _ _ hξ hε l sub sp m := by
      have : 0 ≤ log ε⁻¹ := log_nonneg ((one_le_inv₀ hε).2 (by linarith [half hε l]))
      grw [← l₆, H₆ A hξ hε (half hε l) sub sp m]
    blur_sub_le A ε _ _ hξ hε l shallow sp m := by
      have p : 0 < c.z := lt_of_lt_of_le (by positivity) shallow
      grw [H₇ A hξ hε (by grw [l₇, l]) p ((H₄ g p).mono ?_) sp m, l₇]
      grw [← shallow, ← mul_assoc, l₄, (le_div_iff₀ hε).2 l]
      exact le_of_eq (by field_simp) }

end Grand.Entry
