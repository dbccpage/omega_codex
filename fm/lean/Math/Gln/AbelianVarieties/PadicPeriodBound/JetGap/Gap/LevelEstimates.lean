import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Gap.ModelSteps
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.GridInvariance
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Parts.Part03

open Filter Topology Matrix Fintype MeasureTheory
open scoped NNReal
noncomputable section
namespace PeriodBoundJetGap.Gap.Gd
open AbcFoundations HCone HeightLimitLattices FiniteLengthSystem ValLat JetTheory HeightLimitLattices.Nm

theorem lev {L L' : Type} [RkLat L] [RkLat L'] (x y : Fil L) (z : Fil L') (hm : mass L' = 1)
    (e : ∀ b, val (x.step b) = val (y.step b)) {α β h : ℝ} (A : ℝ≥0) (β0 : 0 ≤ β) (h0 : 0 ≤ h)
    (H : ∀ b, d1 (x.step b) (y.step b) ≤ α + β * (val (z.step b) - val (z.step (b + h)))) :
    dist (x.clip A) (y.clip A) ^ 2 ≤ 4 * A * (2 * A * α + β * h) := by
  have me : (x.clip A).mean = (y.clip A).mean := by
    rw [Fil.mean_eq_integral_step, Fil.mean_eq_integral_step]
    congr 1; ext a; simp only [Fil.step_clip_eq_ite]; split_ifs <;> simp [e]
  have k := (Fil.dist_sq_le_of_within (x.within_clip_self A) (y.within_clip_self A)).1
  rw [Fil.integral_abs_sub_of_mean_eq me] at k
  obtain ⟨i, l⟩ := Fil.integral_d1_le (z.addConst (-h)) z
  rw [hm, Real.sqrt_one, one_mul, Fil.dist_addConst_self hm, abs_neg, abs_of_nonneg h0] at l
  have i₂ : Integrable ((Set.Ioc (-(A : ℝ)) A).indicator fun _ => α) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  have m := integral_mono_of_nonneg (f := fun a => rel ((x.clip A).step a) ((y.clip A).step a))
    (.of_forall fun _ => rel_nonneg _ _) (i₂.add (i.const_mul β)) (.of_forall fun a => by
      have d0 := mul_nonneg β0 (d1_nonneg ((z.addConst (-h)).step a) (z.step a))
      simp only [Fil.step_clip_eq_ite, Pi.add_apply]
      split_ifs with a₁ a₂
      · rw [rel_of_le le_rfl, Set.indicator_of_notMem (fun k => k.1.not_ge a₁)]; linarith
      · rw [Set.indicator_of_mem (show a ∈ Set.Ioc _ _ from ⟨not_le.1 a₁, a₂⟩), Fil.addConst_step, sub_neg_eq_add,
          d1_of_le (z.anti (le_add_of_nonneg_right h0))]
        exact (rel_le_d1 _ _).trans (H a)
      · rw [rel_of_le le_rfl, Set.indicator_of_notMem (fun k => a₂ k.2)]; linarith)
  rw [integral_add' i₂ (i.const_mul β), integral_const_mul, integral_indicator_const _ measurableSet_Ioc,
    Real.volume_real_Ioc_of_le (by linarith [A.coe_nonneg]), smul_eq_mul] at m
  have := mul_le_mul_of_nonneg_left l β0
  refine k.trans ?_
  rw [show (4 : ℝ) * A * (2 * A * α + β * h) = 2 * A * (2 * (2 * A * α + β * h)) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem dist_clip_le_four_div {L : Type} [RkLat L] {x : Fil L} (h : HasSubGaussianMoments x) (n : nrm x ≤ 1) {a : ℝ≥0} (ha : 0 < a) :
    dist x (x.clip a) ≤ 4 / a := by
  have a0 : (0 : ℝ) < a := ha
  refine (abs_le_of_sq_le_sq' ((h.dist_clip_sq_le_of_subGaussian n ha one_le_two).trans (le_of_eq ?_)) (by positivity)).2
  push_cast; field_simp; ring

variable {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)}
theorem one (hM : M.mass = 1) (F : OnePoint (ZMod p) → M.F) (N : Finset (ZMod p)) {a m : ℕ} {τ : ℝ} (t0 : 0 < τ)
    (cv : ∀ s : ZMod p, dist (hR p (N.map ⟨_, OnePoint.coe_injective⟩) (fun v => (a : ℝ≥0) • F v) s)
      (((N.card * a : ℕ) : ℝ≥0) • F s) ≤ 3 * a) (cl : ∀ s : ZMod p, HasSubGaussianMoments (F s) ∧ nrm (F s) ≤ 1)
    (k1 : 1 ≤ N.card * τ ^ 2) (t1 : τ ≤ 1) (ka : N.card ≤ a) (km : 2 * ((N.card : ℝ) * (a * N.card)) + 1 + N.card ≤ τ * m)
    (b : ℝ) (S : Finset (ZMod p)) : ∃ Γ : M.Sub (Fin m),
    m * (val ((F (0 : ZMod p)).step (b + 2 * τ)) - 9 * τ) - S.card * (8 * τ) ≤ lg Γ ∧
      ∀ s ∈ S, Γ ≤ ((F s).step b).comap fun _ (i : Fin m) => (s.val : Kb p) ^ (i : ℕ) := by
  generalize hk : N.card = k at *
  have k0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun e => by rw [e] at k1; norm_num at k1)
  have ka' : (k : ℝ) ≤ a := by exact_mod_cast ka
  have a0 : (0 : ℝ) < a := k0.trans_le ka'
  have an : (a : ℝ≥0) ≠ 0 := by exact_mod_cast a0.ne'
  let Z : OnePoint (ZMod p) → M.F := fun v => HarderNarasimhan.intPart (a * k) ((a : ℝ≥0) • F v)
  have cZ : ∀ s : ZMod p, dist (Z s) ((a : ℝ≥0) • F s) ≤ 1 + a * (4 / k) := fun s => by
    have b0 := mul_le_mul_of_nonneg_left (dist_clip_le_four_div (cl s).1 (cl s).2 (a := k) (by exact_mod_cast k0)) a0.le
    have b1 := HCone.dist_smul (a : ℝ≥0) (F s) ((F s).clip k)
    rw [← Fil.smul_clip an, ← Nat.cast_mul] at b1
    have b3 : dist (((a : ℝ≥0) • F s).clip (a * k : ℕ)) (Z s) ≤ 1 * √M.mass := Fil.dist_round one_pos _
    rw [hM, Real.sqrt_one] at b3
    have b4 := dist_triangle ((a : ℝ≥0) • F s) (((a : ℝ≥0) • F s).clip (a * k : ℕ)) (Z s)
    rw [dist_comm]
    simp only [NNReal.coe_natCast] at b0 b1
    linarith
  set N₁ : Finset (OnePoint (ZMod p)) := N.map ⟨_, OnePoint.coe_injective⟩ with hN₁
  have c0 : (0 : ℝ) < (k * a : ℕ) := by push_cast; positivity
  have key : ∀ s : ZMod p, dist (hR p N₁ Z s) (((k * a : ℕ) : ℝ≥0) • F s) / ((k * a : ℕ) * τ) ≤ 8 * τ := fun s => by
    have b1 := hR_lip N₁ Z (fun v => (a : ℝ≥0) • F v) s (c := 1 + a * (4 / k)) fun v hv => by
      obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hv
      exact cZ t
    rw [hN₁, Finset.card_map, hk, ← hN₁, show (k : ℝ) * (1 + a * (4 / k)) = k + 4 * a by field_simp] at b1
    have b4 := dist_triangle (hR p N₁ Z s) (hR p N₁ (fun v => (a : ℝ≥0) • F v) s) (((k * a : ℕ) : ℝ≥0) • F s)
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left k1 a0.le
    rw [show (8 : ℝ) * τ * ((k * a : ℕ) * τ) = 8 * (a * (k * τ ^ 2)) by push_cast; ring]
    linarith [cv s]
  have kn : ((k * a : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast c0.ne'
  generalize k * a = c at *
  have stp : ∀ s b, ((c : ℝ≥0) • F s).step (c * b) = (F s).step b := fun s b => by
    rw [Fil.smul_step kn, NNReal.coe_natCast, mul_div_cancel_left₀ _ c0.ne']
  have ms : √(mass (M.Sub Unit)) = 1 := by rw [show mass (M.Sub Unit) = 1 from hM, Real.sqrt_one]
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have gap : (0 : ℝ) < c * τ := by positivity
  have kR : (0 : ℝ) ≤ k * (a * k) := by positivity
  obtain ⟨Γ, g1, g2⟩ := finB N Z (a * k) (fun _ => HarderNarasimhan.intLab_intPart _ _) (c * (b + τ)) m (by
    rw [hk]; exact_mod_cast (show 2 * ((k : ℝ) * (a * k)) + 1 ≤ m by nlinarith))
  obtain ⟨Γ', k₁, k₂⟩ := Ta.cut hM Γ N S _ (fun s => (F s).step b) (δ := 8 * τ) (by positivity) fun s hs => by
    have b1 := rel_le_dist (hR p N₁ Z s) ((c : ℝ≥0) • F s) (a := c * (b + τ)) (b := c * b) (by linarith)
    rw [stp, ms, mul_one, show c * (b + τ) - c * b = c * τ by ring] at b1
    exact (rel_mono_left (g2 s hs) _).trans (b1.trans (key s))
  refine ⟨Γ', le_trans ?_ k₁, k₂⟩
  have g := g1 (0 : ZMod p)
  have b1 := rel_le_dist ((c : ℝ≥0) • F (0 : ZMod p)) (hR p N₁ Z (0 : ZMod p)) (a := c * (b + 2 * τ)) (b := c * (b + τ)) (by linarith)
  rw [stp, ms, mul_one, dist_comm, show c * (b + 2 * τ) - c * (b + τ) = c * τ by ring] at b1
  have b2 := val_sub_val ((F (0 : ZMod p)).step (b + 2 * τ)) ((hR p N₁ Z (0 : ZMod p)).step (c * (b + τ)))
  have b3 := rel_nonneg ((hR p N₁ Z (0 : ZMod p)).step (c * (b + τ))) ((F (0 : ZMod p)).step (b + 2 * τ))
  have b6 : val ((hR p N₁ Z (0 : ZMod p)).step (c * (b + τ))) ≤ 1 := (RkLat.val_le_mass _).trans_eq hM
  have b8 := key 0
  rw [hk] at g ⊢
  push_cast at g
  generalize val ((hR p N₁ Z (0 : ZMod p)).step (c * (b + τ))) = u at *
  have b9 := mul_le_mul_of_nonneg_left (show val ((F (0 : ZMod p)).step (b + 2 * τ)) - 8 * τ ≤ u by linarith) m0
  have b10 := mul_le_mul_of_nonneg_left b6 (show 0 ≤ 2 * ((k : ℝ) * (a * k)) + 1 by linarith)
  nlinarith

theorem nums {u : ℝ} {d a T : ℕ} (u10 : 10 ≤ u) (du : (d : ℝ) + 1 ≤ u) (ha : (u ^ (d + 1)) ^ 80 ≤ a)
    (hT : (u ^ (d + 1)) ^ 80 * a ≤ T) : ∃ (k k' m : ℕ) (τ : ℝ), 0 < τ ∧ τ ≤ 1 ∧ 4 ≤ k ∧ 1 ≤ k * τ ^ 2 ∧ k ≤ a ∧ a ≤ T ∧
      2 * ((k : ℝ) * (a * k)) + 1 + k ≤ τ * m ∧ m * (k' + (d + 1)) ≤ T ∧ T < m * (k' + (d + 1) + 1) ∧ 0 < m ∧
      (1 + d * (1 / ((k' : ℝ) + 1))) ^ (d + 1) ≤ 1 + 2 / u ^ 4 ∧
      d * (((k' + 1) ^ d * d.factorial : ℕ) : ℝ) * (τ * (8 * (k' + (d + 1) : ℕ) + 25)) ≤ 1 / u ^ 4 := by
  have u0 : 0 < u := by linarith
  have uw : u ≤ u ^ (d + 1) := le_self_pow₀ (by linarith) d.succ_ne_zero
  have f : (d.factorial : ℝ) ≤ u ^ d := le_trans (by exact_mod_cast d.factorial_le_pow)
    (pow_le_pow_left₀ d.cast_nonneg (by linarith) d)
  have e8 : (u ^ 7) ^ d * u ^ d * u ^ 8 = (u ^ (d + 1)) ^ 8 := by ring
  generalize u ^ (d + 1) = w at *
  have w0 : 0 < w := by linarith
  have w1 : 1 ≤ w := by linarith
  have u6 : u ≤ u ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
  obtain ⟨k', c₁, c₂⟩ : ∃ k' : ℕ, u ^ 6 ≤ k' ∧ k' ≤ u ^ 6 + 1 := ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  obtain ⟨k, c₃, c₄⟩ : ∃ k : ℕ, w ^ 26 ≤ k ∧ k ≤ w ^ 26 + 1 := ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  obtain ⟨q, hq⟩ : ∃ q, q = k' + (d + 1) := ⟨_, rfl⟩
  have u7 : 10 * u ^ 6 ≤ u ^ 7 := by rw [pow_succ' u 6]; gcongr
  have u8 : 10 * u ^ 7 ≤ u ^ 8 := by rw [pow_succ' u 7]; gcongr
  have q7 : (q : ℝ) ≤ u ^ 7 := by rw [hq]; push_cast; linarith
  have q7' : (q : ℝ) ≤ w ^ 7 := q7.trans (by gcongr)
  have q0 : 0 < q := by omega
  have pw : ∀ i j, i < j → 10 * w ^ i ≤ w ^ j := fun i j l =>
    le_trans (by rw [pow_succ' w i]; gcongr; linarith) (pow_le_pow_right₀ w1 l)
  have w26 : w ≤ w ^ 26 := le_self_pow₀ w1 (by norm_num)
  have k27 : (k : ℝ) ≤ w ^ 27 := by linarith [pw 26 27 (by norm_num)]
  have a1 : (1 : ℝ) ≤ a := (one_le_pow₀ w1).trans ha
  obtain ⟨m, m₁, m₂⟩ : ∃ m, m * q ≤ T ∧ T < q * (m + 1) := ⟨T / q, Nat.div_mul_le_self _ _, Nat.lt_mul_div_succ _ q0⟩
  have m₃ : w ^ 73 * a < m + 1 := by
    have a3 : (T : ℝ) < q * (m + 1) := by exact_mod_cast m₂
    refine lt_of_mul_lt_mul_left (a := w ^ 7) ?_ (by positivity)
    calc _ = w ^ 80 * a := by ring
      _ < q * (m + 1) := hT.trans_lt a3
      _ ≤ _ := by gcongr
  have p67 := mul_le_mul_of_nonneg_right (pw 67 73 (by norm_num)) (zero_le_one.trans a1)
  have l67 : w ^ 67 ≤ w ^ 67 * a := le_mul_of_one_le_right (by positivity) a1
  have qm : q ≤ m := by
    have : (q : ℝ) ≤ m := by linarith [pw 7 67 (by norm_num), one_le_pow₀ (n := 7) w1]
    exact_mod_cast this
  refine ⟨k, k', m, 1 / w ^ 13, by positivity, (div_le_one (by positivity)).2 (one_le_pow₀ w1),
    by exact_mod_cast (show (4 : ℝ) ≤ k by linarith), ?_, ?_, ?_, ?_, hq ▸ m₁, by rw [← hq]; nlinarith, by omega, ?_, ?_⟩
  · rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity), ← pow_mul]; exact (one_mul _).trans_le c₃
  · exact_mod_cast k27.trans ((pow_le_pow_right₀ w1 (by norm_num)).trans ha)
  · exact_mod_cast (le_mul_of_one_le_left (by linarith) (one_le_pow₀ w1)).trans hT
  · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    calc _ ≤ (2 * (w ^ 27 * (a * w ^ 27)) + w ^ 54 + w ^ 54) * w ^ 13 := by
          gcongr
          exacts [one_le_pow₀ w1, k27.trans (pow_le_pow_right₀ w1 (by norm_num))]
      _ = 2 * (w ^ 67 * a) + 2 * w ^ 67 := by ring
      _ ≤ _ := by linarith [one_le_pow₀ (n := 67) w1]
  · have x : ((d + 1 : ℕ) : ℝ) * (d * (1 / ((k' : ℝ) + 1))) ≤ 1 / u ^ 4 := by
      calc _ ≤ u * (u * (1 / u ^ 6)) := by push_cast; gcongr <;> linarith
        _ = _ := by field_simp
    have x1 : 1 / u ^ 4 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by linarith))
    refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) _).trans ?_
    rw [← Real.exp_nat_mul]
    refine (Real.exp_le_exp.2 x).trans ?_
    have := (abs_le.1 (Real.abs_exp_sub_one_le (x := 1 / u ^ 4) (by rwa [abs_of_pos (by positivity)]))).2
    rw [abs_of_pos (by positivity)] at this
    rw [show 2 / u ^ 4 = 2 * (1 / u ^ 4) by ring]; linarith
  · rw [← hq]
    calc _ ≤ u * ((u ^ 7) ^ d * u ^ d) * (1 / w ^ 13 * u ^ 8) := by push_cast; gcongr <;> linarith
      _ = u * ((u ^ 7) ^ d * u ^ d * u ^ 8) / (w ^ 8 * w ^ 5) := by rw [← pow_add w]; ring
      _ = u * w ^ 8 / (w ^ 8 * w ^ 5) := by rw [e8]
      _ ≤ u * w ^ 8 / (w ^ 8 * u ^ 5) := by gcongr
      _ = _ := by field_simp

end PeriodBoundJetGap.Gap.Gd
