import Gln.GaussianModel.FiniteCovers.Algebraicity.Flags.Main
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace FiniteCoverTheory.Shtuka₂.Count
open FiniteCoverTheory.Flags MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators
variable {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L]

theorem capped_sup {y z : GaussianFoundations.Flag L} (h : Capped y) (k : Capped z) : Capped (y ⊔ z) :=
  let ⟨_, a, b⟩ := (h.eventually.and k.eventually).exists
  ⟨_, _, le_sup_of_le_left a.1, sup_le a.2 b.2⟩

theorem capped_add {y z : GaussianFoundations.Flag L} (h : Capped y) (k : Capped z) : Capped (y + z) :=
  let ⟨a, b, k⟩ := k
  (h.shift a).of_between (h.shift b) (GaussianFoundations.Flag.add_const y a ▸ add_le_add le_rfl k.1) (GaussianFoundations.Flag.add_const y b ▸ add_le_add le_rfl k.2)

theorem le_shift_cap {M : ℝ} {x y : GaussianFoundations.Flag L} (h : x ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const M)) (k : y ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const M)) : x ≤ GaussianFoundations.Flag.shift y M :=
  h.2.trans (by simpa using (FiniteCoverTheory.Flags.InCap.shift k M).1)

theorem dist_shifts_sq (x y : GaussianFoundations.Flag L) (a b : ℝ) :
    dist (GaussianFoundations.Flag.shift x a) (GaussianFoundations.Flag.shift y b) ^ 2 = dist x y ^ 2 + 2 * (a - b) * (GaussianFoundations.Flag.mean x - GaussianFoundations.Flag.mean y) + GaussianFoundations.rk (⊤ : L) * (a - b) ^ 2 := by
  have := pair_eq (GaussianFoundations.Flag.shift x a) (GaussianFoundations.Flag.shift y b)
  rw [GaussianFoundations.Flag.pair_shift_left, GaussianFoundations.Flag.pair_shift_right, GaussianFoundations.Flag.norm_shift_sq, GaussianFoundations.Flag.norm_shift_sq, GaussianFoundations.Flag.mean_shift] at this
  linarith [pair_eq x y]

theorem dist_clip_sq (y : GaussianFoundations.Flag L) {a b : ℝ} : dist y (clip y a b) ^ 2 = ∫ t, (t - max (min t b) a) ^ 2 ∂y.law := by
  have : (clip y a b) = y.comp _ ((GaussianFoundations.Flag.Score.max a).comp (.min b)) := GaussianFoundations.Flag.ext fun t => by
    refine (clip_apply_eq_ite y a b t).trans (.symm ?_)
    split_ifs
    exacts [y.comp_apply_top _ (by grind), y.comp_apply _ (by grind), y.comp_apply_bot _ (by grind)]
  rw [dist_comm, FiniteCoverTheory.Flags.dist_eq_d2, this, GaussianFoundations.Flag.d2_comp_sq]
  exact integral_congr_ae (.of_forall fun _ => sub_sq_comm ..)

def expMoment (x y : GaussianFoundations.Flag L) : ℝ≥0∞ := ∫⁻ t, .ofReal (exp t) ∂differenceLaw x y

theorem lintegral_strike (t : ℝ) : ∫⁻ c, ENNReal.ofReal (exp c * max (t - c) 0) = .ofReal (exp t) := by
  have h : ∫ u in Ioi (0 : ℝ), exp (-u) * u = 1 := by
    have := Real.Gamma_eq_integral (s := 2) two_pos
    norm_num at this
    exact this.symm
  have hi : IntegrableOn (fun u : ℝ => exp (-u) * u) (Ioi 0) := .of_integral_ne_zero (by rw [h]; norm_num)
  rw [← lintegral_sub_left_eq_self _ t]
  calc _ = ∫⁻ u in Ioi 0, ENNReal.ofReal (exp t * (exp (-u) * u)) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun u => ?_
        by_cases hu : 0 < u
        · simp [hu, hu.le, sub_eq_add_neg, exp_add, mul_assoc]
        · simp [hu, not_lt.1 hu]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _), integral_const_mul, h, mul_one]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      simp only [Pi.zero_apply]; positivity

theorem expMoment_eq_lintegral (x y : GaussianFoundations.Flag L) : expMoment x y = ∫⁻ c, .ofReal (exp c * GaussianFoundations.Flag.excess y x c) := by
  simp_rw [expMoment, ← lintegral_strike]
  rw [lintegral_lintegral_swap (by apply Measurable.aemeasurable; fun_prop)]
  refine lintegral_congr fun c => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal, integral_const_mul, ← differenceLaw_call, strike]
  · exact (((differenceLaw_int x y).sub (integrable_const c)).pos_part).const_mul _
  · exact .of_forall fun t => by simp only [Pi.zero_apply]; positivity

theorem moment_le_sum {M : Type} [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] {α : Type*} (s : Finset α) {μ : α → ℝ} (h0 : ∀ a, 0 ≤ μ a) {x y : GaussianFoundations.Flag L}
    {X Y : α → GaussianFoundations.Flag M} (h : ∀ c, GaussianFoundations.Flag.excess y x c ≤ ∑ a ∈ s, μ a * GaussianFoundations.Flag.excess (Y a) (X a) c) :
    expMoment x y ≤ ∑ a ∈ s, .ofReal (μ a) * expMoment (X a) (Y a) := by
  simp_rw [expMoment_eq_lintegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← lintegral_finsetSum]
  · refine lintegral_mono fun c => ?_
    simp_rw [← ENNReal.ofReal_mul (h0 _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (h0 a) (mul_nonneg (exp_pos c).le (GaussianFoundations.Flag.excess_nonneg _ _ _))]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (h c) (exp_pos c).le).trans_eq ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro a _
    have := (GaussianFoundations.Flag.antitone_excess (Y a) (X a)).measurable
    fun_prop

theorem moment_anti_left {x x' : GaussianFoundations.Flag L} (h : x ≤ x') (y : GaussianFoundations.Flag L) : expMoment x' y ≤ expMoment x y := by
  rw [expMoment_eq_lintegral, expMoment_eq_lintegral]
  gcongr with c

theorem moment_shift_shift (x y : GaussianFoundations.Flag L) (a b : ℝ) : expMoment (GaussianFoundations.Flag.shift x a) (GaussianFoundations.Flag.shift y b) = .ofReal (exp (b - a)) * expMoment x y := by
  rw [expMoment_eq_lintegral, expMoment_eq_lintegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left_eq_self _ (b - a)]
  refine lintegral_congr fun c => ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, call_shift_left, call_shift_right, exp_add, mul_assoc]
  ring_nf

theorem exists_max (x : GaussianFoundations.Flag L) {s : Finset (GaussianFoundations.Flag L)} (hs : s.Nonempty) (hc : ∀ y ∈ s, Capped y) :
    ∃ J, Capped J ∧ (∀ y ∈ s, y ≤ J) ∧ expMoment x J ≤ ∑ y ∈ s, expMoment x y := by
  have : ∃ J, Capped J ∧ (∀ y ∈ s, y ≤ J) ∧ ∀ c, GaussianFoundations.Flag.excess J x c ≤ ∑ y ∈ s, 1 * GaussianFoundations.Flag.excess y x c := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton y => exact ⟨y, hc y (by simp), by simp, by simp⟩
    | cons y s hy _ ih =>
      obtain ⟨J, c, l, m⟩ := ih fun z h => hc z (by simp [h])
      refine ⟨y ⊔ J, capped_sup (hc y (by simp)) c, ?_, fun c => ?_⟩
      · simpa using fun z h => le_sup_of_le_right (l z h)
      · rw [Finset.sum_cons, one_mul]
        refine le_trans ?_ (add_le_add le_rfl (m c))
        rw [excess_eq_shift x (y ⊔ J) c, excess_eq_shift x y c, excess_eq_shift x J c]
        exact gap_add_source ..
  obtain ⟨J, c, l, m⟩ := this
  exact ⟨J, c, l, by simpa using moment_le_sum s (fun _ => zero_le_one) m⟩

theorem prob_displ (h : GaussianFoundations.rk (⊤ : L) = 1) (x y : GaussianFoundations.Flag L) : IsProbabilityMeasure (differenceLaw x y) :=
  isProbabilityMeasure_iff_real.2 (by rw [differenceLaw_mass, h])

theorem moment_self_le_one (h : GaussianFoundations.rk (⊤ : L) = 1) (x : GaussianFoundations.Flag L) : expMoment x x ≤ 1 := by
  have := prob_displ h x x
  refine (lintegral_mono_ae (g := fun _ => 1) ((differenceLaw_le (GaussianFoundations.Flag.le_shift x le_rfl)).mono fun t k => ?_)).trans (by simp)
  simpa using k

theorem moment_smul_le_exp (h : GaussianFoundations.rk (⊤ : L) = 1) {x y : GaussianFoundations.Flag L} {M w δ : ℝ} (hx : x ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const M)) (hy : y ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const M))
    (hl : GaussianFoundations.Flag.mean y = GaussianFoundations.Flag.mean x) (hd : dist x y ≤ 1) (hw : 0 ≤ w) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hM : w * M ≤ δ) :
    expMoment ((w : ℝ) • x) ((w : ℝ) • y) ≤ .ofReal (exp ((1 / 2 + δ) * w ^ 2)) := by
  have := prob_displ h x y
  have b1 := differenceLaw_le (le_shift_cap hy hx)
  have b2 := differenceLaw_le (le_shift_cap hx hy)
  rw [← differenceLaw_rev x y] at b2
  have b2 := ae_of_ae_map (by fun_prop) b2
  have le : ∀ᵐ t ∂differenceLaw x y, exp (w * t) ≤ 1 + w * t + (1 / 2 + δ) * w ^ 2 * t ^ 2 := by
    filter_upwards [b1, b2] with t a b
    have k : |w * t| ≤ δ := by
      rw [abs_mul, abs_of_nonneg hw]
      exact (mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hw).trans hM
    have e := (abs_le.1 (Real.exp_bound (k.trans h1) (n := 3) (by norm_num))).2
    have c : |w * t| ^ 3 ≤ δ * (w * t) ^ 2 := by
      rw [pow_succ', sq_abs]; gcongr
    norm_num [Finset.sum_range_succ, Nat.factorial, -abs_mul] at e
    nlinarith [mul_nonneg h0 (sq_nonneg (w * t))]
  have i1 : Integrable (fun t => 1 + w * t) (differenceLaw x y) := (integrable_const 1).add ((differenceLaw_int x y).const_mul w)
  have i0 : Integrable (fun t : ℝ => t ^ 2) (differenceLaw x y) := differenceLaw_sq x y
  have i2 := i0.const_mul ((1 / 2 + δ) * w ^ 2)
  rw [expMoment, differenceLaw_scale_dil hw, lintegral_map (by fun_prop) (by fun_prop)]
  refine (lintegral_mono_ae (le.mono fun _ => ENNReal.ofReal_le_ofReal)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (i1.fun_add i2) (le.mono fun _ h => (exp_pos _).le.trans h)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add i1 i2, integral_add (integrable_const 1) ((differenceLaw_int x y).const_mul w), integral_const_mul,
    integral_const_mul, differenceLaw_mean, displ_second, hl]
  have : (1 / 2 + δ) * w ^ 2 * dist x y ^ 2 ≤ (1 / 2 + δ) * w ^ 2 :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ dist_nonneg hd)
  simp only [integral_const, probReal_univ, smul_eq_mul]
  linarith [add_one_le_exp ((1 / 2 + δ) * w ^ 2)]

def Near (η : ℝ) (x y : GaussianFoundations.Flag L) : Prop := x ≤ GaussianFoundations.Flag.shift y η ∧ y ≤ GaussianFoundations.Flag.shift x η

namespace Near
variable {η ζ : ℝ} {x y z x' y' : GaussianFoundations.Flag L}

theorem refl (x : GaussianFoundations.Flag L) : Near 0 x x := by simp [Near]
theorem symm (h : Near η x y) : Near η y x := And.symm h
theorem mono (h : Near η x y) (l : η ≤ ζ) : Near ζ x y :=
  ⟨h.1.trans (monotone_shift _ l), h.2.trans (monotone_shift _ l)⟩
theorem trans (h : Near η x y) (k : Near ζ y z) : Near (η + ζ) x z :=
  ⟨by rw [add_comm, ← GaussianFoundations.Flag.shift_shift]; exact h.1.trans (shift_mono _ k.1),
    by rw [← GaussianFoundations.Flag.shift_shift]; exact k.2.trans (shift_mono _ h.2)⟩
theorem add (h : Near η x y) (k : Near ζ x' y') : Near (η + ζ) (x + x') (y + y') := by
  rw [Near, ← shift_add_shift, ← shift_add_shift]
  exact ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩
theorem smul (h : Near η x y) {w : ℝ} (hw : 0 ≤ w) : Near (w * η) ((w : ℝ) • x) ((w : ℝ) • y) := by
  rw [Near, ← GaussianFoundations.Flag.smul_shift _ hw, ← GaussianFoundations.Flag.smul_shift _ hw]
  exact ⟨dil_mono _ h.1, dil_mono _ h.2⟩
theorem push {M : Type} [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] {f : GaussianFoundations.Flag.Map L M} (hf : GaussianFoundations.Flag.Map.IsEmb f) (h : Near η x y) :
    Near η (GaussianFoundations.Flag.map x f) (GaussianFoundations.Flag.map y f) := by
  exact ⟨(GaussianFoundations.Flag.map_mono f h.1).trans_eq (GaussianFoundations.Flag.map_shift _ f _),
    (GaussianFoundations.Flag.map_mono f h.2).trans_eq (GaussianFoundations.Flag.map_shift _ f _)⟩

theorem mean (one : GaussianFoundations.rk (⊤ : L) = 1) {ι : Type} [Fintype ι] [Nonempty ι] {x y : ι → GaussianFoundations.Flag L} {η : ι → ℝ} (h : ∀ j, Near (η j) (x j) (y j)) :
    Near (𝔼 j, η j) (bar x) (bar y) := by
  have e (a : ℝ) : GaussianFoundations.Flag.mean (GaussianFoundations.Flag.const a : GaussianFoundations.Flag L) = a := by rw [GaussianFoundations.Flag.mean_const, one, one_mul]
  have := bar_rel₃ (fun z x y : GaussianFoundations.Flag L => Near (GaussianFoundations.Flag.mean z) x y) ((isClosed_le (α := GaussianFoundations.Flag L) (by fun_prop) (by fun_prop)).inter
    (isClosed_le (α := GaussianFoundations.Flag L) (by fun_prop) (by fun_prop))) (fun _ _ _ a _ _ _ b t => by
      rw [Near, len_chord, ← chord_shift, ← chord_shift]
      exact ⟨chord_mono a.1 b.1 t, chord_mono a.2 b.2 t⟩) (x := fun j => GaussianFoundations.Flag.const (η j)) fun j => (e (η j)).symm ▸ h j
  simpa only [len_bar, e, Fintype.expect_eq_sum_div_card] using this

end Near

theorem dil_between {M w : ℝ} {y : GaussianFoundations.Flag L} (h : y ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const M)) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    ((w : ℝ) • y) ≤ y ∧ y ≤ GaussianFoundations.Flag.shift ((w : ℝ) • y) ((1 - w) * M) := by
  have e : y = (((w : ℝ) • y) + ((1 - w : ℝ) • y)) := by rw [← GaussianFoundations.Flag.add_smul _ h0 (by linarith)]; simp
  have c := FiniteCoverTheory.Flags.InCap.dil h (t := 1 - w) (by linarith)
  constructor
  · simpa [← e] using add_le_add (le_refl ((w : ℝ) • y)) c.1
  · simpa [← e, GaussianFoundations.Flag.add_const] using add_le_add (le_refl ((w : ℝ) • y)) c.2

def Gaussian (V : ℝ) (y : GaussianFoundations.Flag L) : Prop := ∃ v : ℝ≥0, v ≤ V ∧ y.law = gaussianReal 0 v

theorem Gaussian.smul {V c : ℝ} {y : GaussianFoundations.Flag L} (h : Gaussian V y) (h0 : 0 ≤ c) (h1 : c ≤ 1) : Gaussian V ((c : ℝ) • y) := by
  obtain ⟨v, l, e⟩ := h
  refine ⟨_, ?_, by rw [y.smul_eq h0, GaussianFoundations.Flag.law_comp, e, gaussianReal_map_const_mul, mul_zero]⟩
  exact (mul_le_of_le_one_left v.2 (pow_le_one₀ h0 h1)).trans l

theorem Gaussian.dist_clip_sq_le_of_gaussian {V T : ℝ} {y : GaussianFoundations.Flag L} (h : Gaussian V y) (hT : 0 ≤ T) :
    dist y (clip y (-T) T) ^ 2 ≤ 4 * exp (V / 2 - T) := by
  obtain ⟨v, l, e⟩ := h
  rw [dist_clip_sq, e]
  have i (a : ℝ) := integrable_exp_mul_gaussianReal (μ := 0) (v := v) a
  have m (a : ℝ) : ∫ t, exp (a * t) ∂gaussianReal 0 v = exp (v * a ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) a
  calc _ ≤ ∫ t, 2 * exp (-T) * (exp (1 * t) + exp (-1 * t)) ∂gaussianReal 0 v := by
        refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (((i 1).fun_add (i (-1))).const_mul _)
          (.of_forall fun t => ?_)
        dsimp only
        rw [mul_assoc, mul_add, ← exp_add, ← exp_add]
        have p1 := exp_pos (-T + 1 * t)
        have p2 := exp_pos (-T + -1 * t)
        rcases le_total T t with a | a
        · rw [min_eq_right a, max_eq_left (by linarith)]
          nlinarith [quadratic_le_exp_of_nonneg (x := -T + 1 * t) (by linarith)]
        rw [min_eq_left a]
        rcases le_total t (-T) with b | b
        · rw [max_eq_right b]
          nlinarith [quadratic_le_exp_of_nonneg (x := -T + -1 * t) (by linarith)]
        · rw [max_eq_left b]; nlinarith
    _ = 4 * exp (v / 2 - T) := by
      rw [integral_const_mul, integral_add (i 1) (i (-1)), m, m, sub_eq_add_neg, exp_add]
      ring_nf
    _ ≤ _ := by gcongr

def squeeze (T : ℝ) (y : GaussianFoundations.Flag L) : GaussianFoundations.Flag L := GaussianFoundations.Flag.shift (clip y (-T) T) (2 * T - GaussianFoundations.Flag.mean (clip y (-T) T))

section
variable (h : GaussianFoundations.rk (⊤ : L) = 1) {T : ℝ}
include h

theorem len_squeeze (y : GaussianFoundations.Flag L) : GaussianFoundations.Flag.mean (squeeze T y) = 2 * T := by
  rw [squeeze, GaussianFoundations.Flag.mean_shift, h]; ring

theorem inCap_squeeze (hT : 0 ≤ T) (y : GaussianFoundations.Flag L) : squeeze T y ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const (4 * T)) := by
  have c := clip_mem_Icc_const y (a := -T) (b := T) (by linarith)
  have l := len_mono c.1
  have r := len_mono c.2
  rw [GaussianFoundations.Flag.mean_const, h] at l r
  exact FiniteCoverTheory.Flags.InCap.mono (FiniteCoverTheory.Flags.InCap.shift c _) (by linarith) (by linarith)

theorem dist_squeeze (x y : GaussianFoundations.Flag L) : dist (squeeze T x) (squeeze T y) ≤ dist x y := by
  have : dist (clip x (-T) T) (clip y (-T) T) ≤ dist x y := (dist_sup_right_le ..).trans (dist_inf_right_le ..)
  refine (le_of_sq_le_sq ?_ dist_nonneg).trans this
  rw [squeeze, squeeze, dist_shifts_sq, h]
  nlinarith [sq_nonneg (GaussianFoundations.Flag.mean (clip x (-T) T) - GaussianFoundations.Flag.mean (clip y (-T) T))]

theorem Gaussian.dist_squeeze {V : ℝ} {y : GaussianFoundations.Flag L} (g : Gaussian V y) (hT : 0 ≤ T) :
    dist (GaussianFoundations.Flag.shift y (2 * T)) (squeeze T y) ^ 2 ≤ 4 * exp (V / 2 - T) := by
  have l : GaussianFoundations.Flag.mean y = 0 := by
    obtain ⟨v, _, e⟩ := g
    simp [GaussianFoundations.Flag.mean, e]
  rw [squeeze, dist_shifts_sq, h, l]
  nlinarith [sq_nonneg (GaussianFoundations.Flag.mean (clip y (-T) T)), g.dist_clip_sq_le_of_gaussian hT]

end

end FiniteCoverTheory.Shtuka₂.Count
