import Gln.GaussianModel.FiniteCovers.ApproximateModules.Marginals

noncomputable section
namespace FiniteCoverTheory.ApproximateModules
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Flag Set Filter

variable {K F : Lin} [Tensor K] [Complete K] [Tensor F] [Complete F] {j : SitedFieldEmbedding K F} {P : Spins} {m : RankOneConstantFlag F} {σ : ℕ → RankOneConstantFlag K} {ε a b c t t' : ℝ}

theorem Hidden.pair_power_le (h : Hidden j ε m) (cl : Closed K) (o : ∀ s, On (P.sites {0}) (m s)) (bd : m.LawSupportedIn (Icc (-t) t'))
    (a0 : 0 < a) (ab : a ≤ b) (ex : ∀ᶠ l in atTop, P.Exchangeable a b l (σ l)) (lt : b / a * ε < c) (d : ℕ) :
    ∀ᶠ l in atTop, Flag.pair (img j.toEmb (σ l)) (P.statePower (m.shift t) d) ≤ (t + c) ^ d := by
  rcases eq_or_ne d 0 with rfl | d0
  · exact ex.mono fun l e => by simp [(Map.isEmb_ofEmb j.toEmb).mean, e.state.mean]
  obtain ⟨c', lt, up⟩ := exists_between lt
  obtain ⟨k, le⟩ := h.paired_le cl o bd a0 ab lt d (sub_pos.2 (pow_lt_pow_left₀ (show t + c' < t + c by gcongr) (h.pos bd a0 ab lt).le d0))
  have wm : IsWeight (m.shift t) := ⟨t' + t, bd.comp _ measurableSet_Icc fun x m => by constructor <;> linarith [m.1, m.2]⟩
  filter_upwards [ex, eventually_ge_atTop (d + k)] with l e big
  simpa [paired, DeFinettiTheory.marginal_range e] using
    (paired_anti e (P.on_statePower wm (fun s => by simpa using o _) d) le_self_add big le_rfl).trans (le e big)

theorem Hidden.eventually_meanOn_spinSum_le (h : Hidden j ε m) (cl : Closed K) (o : ∀ s, On (P.sites {0}) (m s)) (bd : m.LawSupportedIn (Icc (-t) t'))
    (a0 : 0 < a) (ab : a ≤ b) (ex : ∀ᶠ l in atTop, P.Exchangeable a b l (σ l)) (lt : b / a * ε < c) {η : ℝ} (e0 : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ l in atTop, (img j.toEmb (σ l)).meanOn (spinSum P m d (c * d)) ≤ η := by
  obtain ⟨δ, d0, lt⟩ := exists_pos_mul_lt (sub_pos.2 lt) 2
  rw [lt_sub_comm] at lt
  obtain ⟨T, T0, bd⟩ : ∃ T ≥ 0, m.LawSupportedIn (Icc (-T) T) := ⟨|t| + |t'|, by positivity, bd.mono (by grind)⟩
  obtain ⟨s, l1, l2⟩ := ((eventually_gt_atTop (T + δ)).and (eventually_ge_atTop ((T + δ) ^ 2 / δ))).exists
  have s0 : 0 < s := by linarith
  have bd' : m.LawSupportedIn (Icc (-s) T) := bd.mono (by gcongr; linarith)
  have pos : DeFinettiTheory.Pos (m.shift s) := ⟨s - T, by linarith, T + s, bd.comp _ measurableSet_Icc fun x m => by constructor <;> linarith [m.1, m.2]⟩
  have one : (s⁻¹ • m).shift (Real.log s - δ / s) ≤ DeFinettiTheory.lg (m.shift s) := Flag.le_def.2 fun r => by
    obtain ⟨x, rfl⟩ : ∃ x, r = Real.log s + (x - δ) / s := ⟨s * (r - Real.log s) + δ, by field_simp; ring⟩
    rw [pos.logFlag_apply, shift_apply, shift_apply, Flag.smul_apply _ (inv_pos.2 s0), Real.exp_add, Real.exp_log s0, show _ / s⁻¹ = x by field_simp; ring]
    rcases lt_or_ge T x with l | l
    · simp [(lawSupportedIn_Icc_iff.1 bd).2 x l]
    refine (bd.step_eq (t := max x (-T)) (by grind)).trans_le (m.antitone ?_)
    have k : |max x (-T) - δ| ≤ T + δ := by clear * - l T0 d0; grind
    have e := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := (max x (-T) - δ) / s) (by rw [abs_div, abs_of_pos s0, div_le_one s0]; linarith))).2
    rw [div_pow, ← sq_abs (_ - δ)] at e; grw [k, (div_le_iff₀ d0).1 l2] at e
    refine le_trans (b := s * Real.exp ((max x (-T) - δ) / s) - s) (by gcongr; simp) ?_
    field_simp at e; linarith
  have all (d : ℕ) : (s⁻¹ • spinSum P m d).shift (d * (Real.log s - δ / s)) ≤ DeFinettiTheory.lg (P.statePower (m.shift s) d) := by
    induction d with
    | zero => exact fun r => by simp [spinSum, (pos_const one_pos).logFlag_apply, const_apply, Flag.zero_apply]
    | succ d ih =>
      rw [P.statePower_succ, (pos.statePower P d).lg_times_eq_add (pos.map _), pos.logFlag_map, spinSum, Flag.smul_add _ _ (inv_pos.2 s0).le, Nat.cast_succ, add_one_mul,
        ← shift_shift, ← shift_add, ← add_shift]
      exact add_le_add ih fun r => by simpa [Flag.smul_apply _ (inv_pos.2 s0)] using one r
  have q : s + (c - 2 * δ) < s * Real.exp ((c - δ) / s) := by grw [← Real.add_one_le_exp]; field_simp; linarith
  have q0 := h.pos bd' a0 ab lt
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one (q0.trans q)).2 q)).eventually_le_const e0] with d small
  filter_upwards [ex, h.pair_power_le cl o bd' a0 ab ex lt d] with l e le
  have w : IsWeight (img j.toEmb (σ l)) := .map e.state.bounded _
  have k := (riemann_pair w (pos.statePower P d).isWeight (pow_pos (q0.trans q) d) 1).trans le
  rw [← le_div_iff₀' (by positivity), ← div_pow, Finset.sum_range_one] at k
  refine (meanOn_mono (w.eq_top le_rfl) ?_).trans (k.trans small)
  convert Flag.le_def.1 (all d) (d * (Real.log s + (c - δ) / s)) using 1
  · rw [shift_apply, Flag.smul_apply _ (inv_pos.2 s0)]; congr 1; field_simp; ring
  · rw [(pos.statePower P d).logFlag_apply, Real.exp_nat_mul, Real.exp_add, Real.exp_log s0]; simp

theorem exchangeable_shadow (j : SitedFieldEmbedding K F) {ρ : RankOneConstantFlag F} (s : IsState (P.sites {0}) ρ) (bd : ρ.LawSupportedIn (Icc a b)) (a0 : 0 < a) {l : ℕ} (l0 : 0 < l) :
    P.Exchangeable a b l (shadowOver j (P.statePower ρ l)) := by
  have sc := P.lawSupportedIn_statePower bd a0.le
  have st (l) : IsState (P.sites (Iio l)) (shadowOver j (P.statePower ρ l)) := ⟨shadowOver_on j (sc l) (P.isState_statePower s l).on,
    ⟨b ^ l, (lawSupportedIn_shadowOver j (sc l)).mono (by gcongr; positivity)⟩, by rw [mean_shadowOver j (sc l), (P.isState_statePower s l).mean]⟩
  have b0 : 0 < b := one_pos.trans_le (by simpa [s.mean] using bd.mean_mem.2)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 l0
  have w := P.isWeight_statePower s.bounded l; have w' : IsWeight (img (P.copy l) ρ) := .map s.bounded _
  have r := lawSupportedIn_Icc_iff.1 (bd.map (.ofEmb (P.copy l)))
  refine ⟨st _, ⟨_, pow_pos a0 _, (lawSupportedIn_shadowOver j (sc _)).mono Icc_subset_Ici_self⟩,
    fun π => by rw [← shadowOver_perm j (sc _)]; congr 1; exact P.shuffle_statePower s π,
    l, l.lt_succ_self, _, (show Iio l = Iio (l + 1) \ {l} by grind) ▸ st l, ?_, ?_⟩
  · rw [← shadowOver_smul j (sc l) a0.le]
    refine shadowOver_mono j (DeFinettiTheory.lawSupportedIn_const_smul (sc l) a0.le) (sc _) (times_const w a0 ▸ times_mono w (.const a0.le) w w' le_rfl fun x => ?_)
    simp only [const_apply]; split; exacts [r.1.ge.trans (Flag.antitone _ ‹_›), bot_le]
  · rw [← shadowOver_smul j (sc l) b0.le]
    refine shadowOver_mono j (sc _) (DeFinettiTheory.lawSupportedIn_const_smul (sc l) b0.le) (times_const w b0 ▸ times_mono w w' w (.const b0.le) le_rfl fun x => ?_)
    simp only [const_apply]; split; exacts [le_top, (r.2 x (not_le.1 ‹_›)).le]

end FiniteCoverTheory.ApproximateModules
