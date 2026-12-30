import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.ValueFromBandProfiles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Cover.BadPrimePeriodAvoidance

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Close Filter Topology MeasureTheory
open GaussianFoundations.Ideles (Place DegOne pnorm)
open FormsAsCovers.Summit.Near (Avoids meanAt)

variable {F : Type} [Field F] [NumberField F] (S : Finset (Place F)) {b : Place F → ℝ}

def periodic : Filter ℕ := atTop ⊓ comap (fun L (𝔭 : S) => ((L : ℝ) : AddCircle (Real.log (pnorm 𝔭.1)))) (𝓝 0)

instance : (periodic S).NeBot := by
  have (𝔭 : S) : Fact (0 < Real.log (pnorm 𝔭.1)) := ⟨by linarith [Near.half_lt_log 𝔭.1]⟩
  have := mapClusterPt_zero_atTop_nsmul fun 𝔭 : S => ((1 : ℝ) : AddCircle (Real.log (pnorm 𝔭.1)))
  rw [periodic, neBot_inf_comap_iff_map, inf_comm]
  simpa only [Pi.smul_def, ← AddCircle.coe_nsmul, nsmul_one] using! this

instance : (periodic S).IsCountablyGenerated := by unfold periodic; infer_instance

variable {S}

theorem eventually_avoids {δ ε y : ℝ} (h : ∀ 𝔭 ∈ S, ∀ j : ℤ, δ ≤ |y - j * Real.log (pnorm 𝔭)|) (lt : ε < δ) (k : ℕ) : ∀ᶠ L : ℕ in periodic S, Avoids S ε (y + ↑(k * L)) := by
  refine S.eventually_all.2 fun 𝔭 m => ?_
  have lim := (tendsto_pi_nhds.1 (tendsto_comap.mono_left (show periodic S ≤ _ from inf_le_right)) ⟨𝔭, m⟩).nsmul k
  filter_upwards [lim.norm.eventually_lt_const (u := δ - ε) (by simpa)] with L near j
  rw [← AddCircle.coe_nsmul, AddCircle.norm_eq, nsmul_eq_mul] at near
  generalize round (_ : ℝ) = i at near
  have := h 𝔭 m (j - i)
  push_cast at this ⊢
  rw [sub_mul] at this
  grind only [abs, max_def]

theorem not_persists (h : ∀ δ > 0, ∀ y : Fin 2 → ℝ, |y 0| ≤ 1 / 2 → (∀ i, ∀ 𝔭 ∈ S, ∀ j : ℤ, δ ≤ |y i - j * Real.log (pnorm 𝔭)|) → ∃ (w : Weights) (Φ : ℝ → ℝ), Continuous Φ ∧
    HasCompactSupport Φ ∧ ∫ t, Φ t = 1 ∧ ∃ᶠ L : ℕ in atTop, ∀ i, ∑ j, w.c L j * meanAt b Φ (y i + ↑((j.1 + 1) * L)) ≤ 1 / 3) : ¬Persists b := by
  rintro ⟨r, m, one, t⟩
  obtain ⟨y, out, near⟩ := ((Set.countable_range fun x : S × ℤ × Fin 2 => x.2.1 * Real.log (pnorm x.1.1) - x.2.2 * r).dense_compl ℝ).exists_between one_half_pos
  obtain ⟨δ, pos, far⟩ := Eventually.exists_gt (a := 0) <| eventually_all.2 fun i : Fin 2 => S.eventually_all.2 fun 𝔭 k =>
    (eventually_le_nhds (norm_pos_iff.2 (show ((y + i * r : ℝ) : AddCircle (Real.log (pnorm 𝔭))) ≠ 0 from fun z =>
      let ⟨j, e⟩ := (AddCircle.coe_eq_zero_iff _).1 z; out ⟨(⟨𝔭, k⟩, j, i), by rw [zsmul_eq_mul] at e; simp [e]⟩)))
  obtain ⟨w, Φ, c, k, total, h⟩ := h δ pos (y + · * r) (by simpa [abs_of_pos near.1] using near.2.le) fun i 𝔭 m j => (far i 𝔭 m).trans (le_of_eq_of_le (by simp [← zsmul_eq_mul, AddCircle.coe_period])
    (QuotientAddGroup.norm_mk_le_norm (S := .zmultiples (Real.log (pnorm 𝔭))) (m := y + i * r - j * Real.log (pnorm 𝔭))))
  have t := ((Complex.continuous_re.tendsto _).comp (t (u := (Φ ·)) (by fun_prop) (k.comp_left Complex.ofReal_zero))).comp (tendsto_atTop_add_const_left _ y tendsto_id)
  have := le_of_tendsto_of_frequently ((w.tendsto t).comp tendsto_natCast_atTop_atTop) <| h.mono fun L l =>
    le_of_eq_of_le (by simp [Near.window_real, mul_add, Finset.sum_add_distrib, add_right_comm y r]) (add_le_add (l 0) (l 1))
  rw [integral_complex_ofReal, total] at this
  norm_num at this; linarith

theorem exists_cap (pos : 0 ≤ b) {Φ : ℝ → ℝ} (c : Continuous Φ) (k : HasCompactSupport Φ) : ∃ B : ℝ → ℝ, Continuous B ∧ HasCompactSupport B ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| < δ → |meanAt b Φ x - meanAt b Φ y| ≤ ε * meanAt b B x := by
  obtain ⟨R, pR, out⟩ := k.exists_pos_le_norm
  let B : ContDiffBump (0 : ℝ) := ⟨R + 1, R + 2, by positivity, by simp⟩
  have sum {u : ℝ → ℝ} (k : HasCompactSupport u) (x) : HasSum (fun v : DegOne F => Close.weight v * b v * u (Real.log (pnorm v.1) - x)) (meanAt b u x) := by
    obtain ⟨R, -, out⟩ := k.exists_pos_le_norm
    refine (summable_of_hasFiniteSupport ((eventually_cofinite.1 ((Close.tendsto_log (F := F)).eventually_ge_atTop (R + x))).subset fun v ne l => ?_)).hasSum
    exact ne (mul_eq_zero_of_right _ (out _ ((le_sub_iff_add_le.2 l).trans (le_abs_self _))))
  refine ⟨B, B.continuous, B.hasCompactSupport, fun ε e => ?_⟩
  obtain ⟨δ, d, near⟩ := Metric.uniformContinuous_iff.1 (k.uniformContinuous_of_continuous c) ε e
  refine ⟨_, lt_min d one_pos, fun x y l => ((sum k x).sub (sum k y)).norm_le_of_bounded ((sum B.hasCompactSupport x).mul_left ε) fun v => ?_⟩
  have w := mul_nonneg (Close.weight_nonneg v) (pos v)
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg w, mul_left_comm ε]
  refine mul_le_mul_of_nonneg_left ?_ w
  generalize Real.log _ = t
  obtain m | m := le_total |t - x| (R + 1)
  · rw [B.one_of_mem_closedBall (by simpa), mul_one]
    exact (near (by rw [dist_sub_left]; exact (lt_min_iff.1 l).1)).le
  rw [out (t - x) (by rw [Real.norm_eq_abs]; linarith), out (t - y) (by rw [Real.norm_eq_abs]; linarith [abs_sub_le t y x, abs_sub_comm x y, (lt_min_iff.1 l).2])]
  simpa using mul_nonneg e.le B.nonneg

theorem not_persists_rational (nonneg : 0 ≤ b) (h : ∀ δ > 0, ∃ (w : Weights) (Φ : ℝ → ℝ), Continuous Φ ∧ HasCompactSupport Φ ∧ ∫ t, Φ t = 1 ∧ ∀ y : Fin 2 → ℚ, |(y 0 : ℝ)| ≤ 1 / 2 →
    (∀ i, ∀ 𝔭 ∈ S, ∀ j : ℤ, δ ≤ |y i - j * Real.log (pnorm 𝔭)|) → ∃ᶠ L : ℕ in atTop, ∀ i, ∑ j, w.c L j * meanAt b Φ (y i + ((j.1 + 1) * L : ℕ)) ≤ 1 / 4) : ¬Persists b := by
  rintro ⟨r, m, one, t⟩
  obtain ⟨y, out, near⟩ := ((Set.countable_range fun x : S × ℤ × Fin 2 => x.2.1 * Real.log (pnorm x.1.1) - x.2.2 * r).dense_compl ℝ).exists_between (x := 0) (y := 1 / 4) (by simp)
  obtain ⟨δ, pos, far⟩ := Eventually.exists_gt (a := 0) <| eventually_all.2 fun i : Fin 2 => S.eventually_all.2 fun 𝔭 k =>
    (eventually_le_nhds (norm_pos_iff.2 (show ((y + i * r : ℝ) : AddCircle (Real.log (pnorm 𝔭))) ≠ 0 from fun z =>
      let ⟨j, e⟩ := (AddCircle.coe_eq_zero_iff _).1 z; out ⟨(⟨𝔭, k⟩, j, i), by rw [zsmul_eq_mul] at e; simp [e]⟩)))
  replace far (i : Fin 2) (𝔭 m) (j : ℤ) : δ ≤ |y + i * r - j * Real.log (pnorm 𝔭)| := (far i 𝔭 m).trans (le_of_eq_of_le (by simp [← zsmul_eq_mul, AddCircle.coe_period])
    (QuotientAddGroup.norm_mk_le_norm (S := .zmultiples (Real.log (pnorm 𝔭))) (m := y + i * r - j * Real.log (pnorm 𝔭))))
  obtain ⟨w, Φ, c, k, total, h⟩ := h _ (half_pos pos)
  have lim {u : ℝ → ℝ} (c : Continuous u) (k : HasCompactSupport u) : Tendsto (fun x => ∑ i : Fin 2, meanAt b u (y + i * r + x)) atTop (𝓝 (m * ∫ t, u t)) := by
    simpa [Function.comp_def, Near.window_real, integral_complex_ofReal, add_right_comm y r] using
      ((Complex.continuous_re.tendsto _).comp (t (u := (u ·)) (by fun_prop) (k.comp_left Complex.ofReal_zero))).comp (tendsto_atTop_add_const_left _ y tendsto_id)
  obtain ⟨⟨B, cB, kB, cap⟩, C, bounded⟩ := And.intro (exists_cap nonneg c k) w.bounded
  obtain ⟨η, pη, tiny⟩ := exists_pos_mul_lt (a := (1 / 4 : ℝ)) (by simp) (w.m * C)
  obtain ⟨ε, pε, small⟩ := exists_pos_mul_lt pη (m * ∫ t, B t)
  obtain ⟨ρ, pρ, cap⟩ := cap ε pε
  choose q close using fun i : Fin 2 => Rat.denseRange_cast.exists_dist_lt (y + i * r) (ε := min ρ (min (δ / 2) (1 / 4))) (by positivity)
  simp only [lt_min_iff, Real.dist_eq] at close
  have err : ∀ᶠ x in atTop, |∑ i : Fin 2, (meanAt b Φ (y + i * r + x) - meanAt b Φ (q i + x))| ≤ η := (((lim cB kB).mul_const ε).eventually_le_const small).mono fun x l =>
    (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => cap _ _ (by simpa using (close i).1)).trans (by rwa [← Finset.mul_sum, mul_comm]))
  obtain ⟨L, upper, lower, err⟩ := ((h q (by have := (close 0).2.2; simp at this; grind) fun i 𝔭 m j => by
    linarith [far i 𝔭 m j, (close i).2.1, abs_sub_le (y + i * r) (q i) (j * Real.log (pnorm 𝔭))]).and_eventually (tendsto_natCast_atTop_atTop.eventually
      (((w.tendsto (lim c k)).eventually_const_lt (u := 3 / 4) (by rw [total]; linarith)).and
        (eventually_all.2 fun j : Fin w.m => (tendsto_id.const_mul_atTop (Nat.cast_add_one_pos j.1)).eventually err)))).exists
  have := Finset.sum_le_sum (s := .univ) fun j _ => (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul (bounded L j) (err j) (abs_nonneg _) ((abs_nonneg _).trans (bounded L j))))
  simp only [Fin.forall_fin_two, Fin.sum_univ_two, id, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_succ] at this upper lower
  linarith

end FormsAsCovers.Summit.Fibres
