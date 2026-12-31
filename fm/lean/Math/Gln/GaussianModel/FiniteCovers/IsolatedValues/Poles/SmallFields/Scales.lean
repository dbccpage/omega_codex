import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.SmallFields.IndependentLists
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.SmallFields.RandomFactors
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Words.Defs

noncomputable section
namespace FiniteCoverTheory.Isolation.Small.Far
open Filter MeasureTheory Topology
variable (F : Far)

def scale (κ Λ : ℕ) (α : Fin (Λ ^ κ) → unitInterval) : Scale F.L := ⟨Λ / (10 * κ), Λ ^ κ, fun r x => α r * (F.rep x).1 Λ⟩

def scales : Filter (Scale F.L) :=
  .comk (fun A => ∀ᶠ κ in atTop, Tendsto (fun Λ => volume (F.scale κ Λ ⁻¹' A)) F.U (𝓝 0)) (by simp)
    (fun _ h _ l => h.mono fun _ h => tendsto_nhds_bot_mono' h fun _ => measure_mono (Set.preimage_mono l))
    fun _ a _ b => (a.and b).mono fun _ h => tendsto_nhds_bot_mono' (add_zero (0 : ENNReal) ▸ h.1.add h.2 :) fun _ => measure_union_le _ _

theorem always {P : Scale F.L → Prop} (h : ∀ κ ≠ 0, ∀ᶠ Λ in F.U, ∀ α, P (F.scale κ Λ α)) : ∀ᶠ σ in F.scales, P σ :=
  (eventually_ne_atTop 0).mono fun κ z => tendsto_nhds_of_eventually_eq <| (h κ z).mono fun _ h => ae_iff.1 (.of_forall h)

theorem le_digits {κ : ℕ} (z : κ ≠ 0) (Q : ℕ) : ∀ᶠ Λ in F.U, Q ≤ Λ / (10 * κ) :=
  (F.ge _).mono fun _ => (Nat.le_div_iff_mul_le (by omega)).2

theorem short_le {κ : ℕ} (z : κ ≠ 0) (Q : ℕ) (c : F.short) : ∀ᶠ Λ in F.U, |c.1 Λ| ^ Q ≤ 2 ^ (Λ / (10 * κ)) := by
  filter_upwards [c.2 (Q * (20 * κ)), F.le_digits z 1] with Λ h o
  refine le_of_pow_le_pow_left₀ (n := 20 * κ) (by omega) (by positivity) ?_
  rw [← pow_mul, ← pow_mul]
  exact h.trans (pow_le_pow_right₀ one_le_two (by linarith [Nat.lt_mul_div_succ Λ (b := 10 * κ) (by omega), Nat.mul_le_mul_left κ o]))

theorem null_le {f : F.moderate} (h : F.res f = 0) (κ Q : ℕ) : ∀ᶠ Λ in F.U, |f.1 Λ| ≤ (2 ^ (Q * Λ ^ κ * (Λ / (10 * κ))))⁻¹ := by
  filter_upwards [F.res_eq_zero.1 h (1 + κ + 1), F.ge Q] with Λ h l
  rw [← one_div, le_div_iff₀' (by positivity)]
  refine le_trans ?_ h.le
  rw [bound, pow_add, pow_add, pow_one]
  gcongr
  exacts [one_le_two, Nat.div_le_self _ _]

theorem abs_mul_le (α : unitInterval) {x b : ℝ} (h : |x| ≤ b) : |α * x| ≤ b := by
  rw [abs_mul, abs_of_nonneg α.2.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) α.2.2).trans h

theorem hasScales : HasScales F.k F.scales where
  neBot := ⟨fun e => by
    obtain ⟨κ, h⟩ := (mem_comk.1 (empty_mem_iff_bot.2 e)).exists
    simp at h⟩
  large Q := F.always fun κ z => by
    filter_upwards [F.ge Q, F.ge 1, F.le_digits z Q, F.short_le z Q (⟨_, F.short_self⟩ ^ κ)] with Λ a o b c α
    refine ⟨a.trans (Nat.le_self_pow z _), b, ?_⟩
    have c : (Λ ^ κ) ^ Q ≤ 2 ^ (Λ / (10 * κ)) := by zify; simpa using c
    have := Real.log_le_log (by positivity) (Nat.cast_le.2 c)
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow 2, Real.log_pow] at this
    exact this.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ((Real.log_le_sub_one_of_pos (by simp)).trans (by norm_num)))
  small x := by
    obtain ⟨a, h⟩ := (F.rep x).2
    refine (eventually_ge_atTop a).mono fun κ l => tendsto_nhds_of_eventually_eq ?_
    filter_upwards [h, F.ge 1] with Λ h o
    exact ae_iff.1 (.of_forall fun α r => abs_mul_le _ (h.trans (bound_mono o l)))
  spread {ι} _ e h := by
    refine mem_comk.2 ?_
    filter_upwards [F.apart (f := fun i => F.rep (e i)) (by simpa using h), eventually_ne_atTop 0] with κ h z
    have t := ENNReal.tendsto_ofReal ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_atTop.2 (F.le_digits z))).inv_tendsto_atTop
    rw [ENNReal.ofReal_zero] at t
    refine tendsto_nhds_bot_mono t ?_
    filter_upwards [h, F.le_digits z 4] with Λ h l
    refine volume_not_spread (t := Λ / (10 * κ)) (v := fun i => (F.rep (e i)).1 Λ) l fun c n b => (inv_le_iff_one_le_mul₀' (by positivity)).2 (h c n fun i => ?_)
    grw [b i, ← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by linarith [Nat.div_mul_le_self Λ (10 * κ)])
  smul g x Q := F.always fun κ z => by
    filter_upwards [F.null_le (f := F.rep (g • x) - g • F.rep x) (by simp) κ Q] with Λ h α r
    refine le_of_eq_of_le (congrArg _ ?_) (abs_mul_le (α r) h)
    simp [scale]
    ring
  relation {ι} _ x e h Q := F.always fun κ z => by
    obtain ⟨q, c, p, h⟩ := F.relation h
    filter_upwards [p, F.null_le h κ Q, F.short_le z Q q, eventually_all.2 fun i => F.short_le z Q (c i)] with Λ p h a b α
    obtain ⟨n, s⟩ := Int.eq_ofNat_of_zero_le p.le
    rw [s, Nat.abs_cast] at a
    refine ⟨n, fun i => (c i).1 Λ, by omega, (mod_cast a : n ^ Q ≤ 2 ^ (Λ / (10 * κ))), b, fun r => le_of_eq_of_le (congrArg _ ?_) (abs_mul_le (α r) h)⟩
    simp [scale, s, mul_sub, Finset.mul_sum, mul_left_comm]

end FiniteCoverTheory.Isolation.Small.Far
