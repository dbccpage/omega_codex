import Gln.GaussianModel.AllRanks.HodgeSign.BallMass
import Gln.GaussianModel.AllRanks.HodgeSign.TubeReflection
import Gln.GaussianModel.AllRanks.Chart.Sharp
import Gln.GaussianModel.AllRanks.EntryTimes.Atoms
import Gln.GaussianModel.AllRanks.EntryTimes.Analysis.Integrals

noncomputable section

namespace Grand.HodgeSignConclusion

open MeasureTheory Set Real Tube Entry Limit AtomicBall

open scoped SchwartzMap

variable {n : ℕ} {N : Window} {c : Chain n} {χ : AtomicBall n N → ℝ} {R R' K t τ : ℝ}

abbrev Pol (J : ℝ → ℝ) : Prop := Bounded (fun R : ℝ => R) J

theorem Pol.app {J : ℝ → ℝ} {ι : Type} {R r : ι → ℝ} (h : Pol J) (b : Bounded R r) : Bounded R fun i => J (r i) := (h.comp r).trans b

theorem pol_id : Pol fun R => R := .self

def twoSidedDecay (c : Chain n) (t : ℝ) : ℝ := min √(spread c t) (√(spread c t))⁻¹

theorem twoSidedDecay_nonneg : 0 ≤ twoSidedDecay c t := by unfold twoSidedDecay; positivity

theorem exists_spread_eq_one (s : 0 < c.z) : ∃ τ, spread c τ = 1 :=
  ⟨c.z * -log (spread c 0), by rw [spread_eq c _ 0, sub_zero, mul_div_cancel_left₀ _ s.ne', exp_neg, exp_log (spread_pos s 0), inv_mul_cancel₀ (spread_pos s 0).ne']⟩

theorem integral_peak {z : ℝ} (h : 0 < z) (τ : ℝ) : Integrable (fun t => exp (-|t - τ| / z)) ∧ ∫ t, exp (-|t - τ| / z) = 2 * z := by
  simpa using And.intro (hasTotal_peak h τ).1 (hasTotal_peak h τ).2

variable (c) in
theorem integral_twoSidedDecay : Integrable (twoSidedDecay c) ∧ ∫ t, twoSidedDecay c t = 4 * c.z := by
  unfold twoSidedDecay
  rcases c.z_nonneg.eq_or_lt' with s | s
  · simp [spread_of_sharp s, s]
  obtain ⟨τ, h⟩ := exists_spread_eq_one s
  have (t : ℝ) : min √(spread c t) (√(spread c t))⁻¹ = exp (-|t - τ| / (c.z * 2)) := by
    rw [spread_eq c t τ, h, mul_one, ← exp_half, ← exp_neg, ← exp_monotone.map_min, div_div, ← neg_div, min_div_div_right (by positivity)]
    congr 2; grind
  simp only [this]
  exact (integral_peak (by positivity) τ).imp_right fun e => e.trans (by ring)

theorem abs_le_of_sqrt_one_add_spread_mul_le {x : ℝ} (h : √(1 + spread c t) * |x| ≤ K) (l : 1 ≤ spread c t) : |x| ≤ K * twoSidedDecay c t := by
  have o := one_le_sqrt.2 l
  rw [twoSidedDecay, min_eq_right ((inv_le_one_of_one_le₀ o).trans o), le_mul_inv_iff₀' (by positivity)]
  exact le_trans (by gcongr; simp) h

theorem spread_le_sq_mul_of_spread_le (o : 1 ≤ R) (l : spread c t ≤ R) : spread c t ≤ R ^ 2 * twoSidedDecay c t := by
  rcases (spread_nonneg c t).eq_or_lt' with z | p
  · simp [twoSidedDecay, z]
  have a : √(spread c t) ≤ R := sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [twoSidedDecay, mul_min_of_nonneg _ _ (sq_nonneg R), le_min_iff, le_mul_inv_iff₀ (by positivity), sq]
  exact ⟨(mul_self_sqrt p.le).ge.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sqrt_nonneg _)), by gcongr⟩

structure Cut (R : ℝ) (χ : AtomicBall n N → ℝ) : Prop where
  mem (B : AtomicBall n N) : χ B ∈ Icc 0 1
  upper {B : AtomicBall n N} : χ B ≠ 0 → B.density ≤ R
  lower {B : AtomicBall n N} : χ B ≠ 1 → 1 ≤ R * B.density
  anti (c : Chain n) : AntitoneOn (fun t => χ (c.ball N t)) (c.times N.mod)

theorem Cut.mono (h : Cut R χ) (l : R ≤ R') : Cut R' χ :=
  ⟨h.1, fun a => (h.2 a).trans l, fun a => (h.3 a).trans (mul_le_mul_of_nonneg_right l (density_nonneg _)), h.4⟩

theorem Cut.of_rank (h : Cut R χ) {B : AtomicBall n N} (r : B.rank ≠ n) : χ B = 1 := by_contra fun a => by have := h.3 a; norm_num [density_of_rank r] at this

theorem Cut.zero (h : Cut R χ) (hn : n ≠ 0) : χ 0 = 1 := h.of_rank (by simpa using hn.symm)

variable (n N) in
theorem cut_exact (j : ℤ) : Cut (2 * max ((11 / 10) ^ j) ((11 / 10) ^ (-j))) (exactCut (n := n) N j 0) where
  mem B := ⟨exactCut_nonneg .., exactCut_le_one ..⟩
  upper {B} h := le_of_not_ge fun l => h ((exactCut_zero ..).trans (stepAt_eq_zero (le_trans (by gcongr <;> norm_num) l)))
  lower {B} h := by
    grw [← le_of_not_ge fun l => h ((exactCut_zero ..).trans (stepAt_eq_one l)), ← le_max_right, zpow_neg]
    field_simp; norm_num
  anti c t _ t' m l := by simpa using stepAt_anti j (precedes m l).density_le

def along (χ : AtomicBall n N → ℝ) (c : Chain n) : ℝ → ℝ := (c.times N.mod).indicator fun t => χ (c.ball N t)

theorem along_of_mem (h : t ∈ c.times N.mod) : along χ c t = χ (c.ball N t) := indicator_of_mem h _

theorem along_of_notMem (h : t ∉ c.times N.mod) : along χ c t = 0 := indicator_of_notMem h _

theorem Cut.along_mem (h : Cut R χ) (c t) : along χ c t ∈ Icc 0 1 := by
  by_cases m : t ∈ c.times N.mod
  exacts [along_of_mem m ▸ h.1 _, by simp [along_of_notMem m]]

theorem Cut.antitone (h : Cut R χ) (c) : Antitone (along χ c) := fun t t' l => by
  by_cases m : t' ∈ c.times N.mod
  · have m' := c.isLowerSet_times _ l m
    simpa only [along_of_mem m, along_of_mem m'] using h.4 c m' m l
  · exact (along_of_notMem m).trans_le (h.along_mem c t).1

theorem total_of_hasTotal {F : AtomicBall n N → ℝ} {a T} (h : HasTotal (fun t => along χ c t * F (c.ball N t)) a T) (e : χ 0 * F 0 = a) :
    c.total N (fun B => χ B * F B) = T := by
  rw [← h.2, Chain.total, e]
  simp [along, indicator]

theorem zeroMass_zero (φ : Euc (Fin n) → ℝ) : (0 : AtomicBall n N).zeroMass φ = φ 0 := by simp [zeroMass, show (0 : AtomicBall n N).q' = 0 from rfl]

theorem hasTotal_before {M : ℕ} [NeZero M] (m : τ ∈ c.times M) (φ) : HasTotal (fun t => (Iic τ).indicator 1 t * c.mass M t φ) (φ 0) (c.before M τ φ) :=
  (((hasTotal_step τ).mul (φ 0)).add (hasTotal_integral ((c.integrableOn_Iic M m φ).integrable_indicator measurableSet_Iic))).congr
    (fun t => by by_cases h : t ≤ τ <;> simp [h]) (by simp) (by rw [integral_indicator measurableSet_Iic, Chain.before])

theorem measurable_zeroMass (c : Chain n) (N) (φ : 𝓢(Euc (Fin n), ℝ)) : Measurable fun t => (c.ball N t).zeroMass φ := by
  have (t : ℝ) : (c.ball N t).zeroMass φ = ∫ v, φ (exp (t / c.z) • v) ∂BallForms.gauss (blur c 0) := by
    rw [← integral_gauss_smul (blur_nonneg c 0) φ.continuous, zeroMass, Entry.q'_ball, blur_eq c t 0, ← exp_nat_mul, sub_zero, mul_div_assoc, Nat.cast_ofNat]
  simp only [this]
  exact (Continuous.stronglyMeasurable (by fun_prop)).integral_prod_right.measurable

theorem sqrt_trace (c : Chain n) (N t) : √(c.ball N t).q'.trace = spread c t := by rw [Entry.q'_ball, spread]

structure Anchor (R : ℝ) (χ : AtomicBall n N → ℝ) (c : Chain n) (τ : ℝ) : Prop where
  cut : Cut R χ
  size : N.size ≤ R
  mem : τ ∈ c.times N.mod
  radius : spread c τ ≤ R
  apart {t : ℝ} : t ∈ c.times N.mod → χ (c.ball N t) ≠ (Iic τ).indicator 1 t → (c.ball N t).HeightLE R ∨ (c.ball N t).Spaced R ∧ 1 ≤ spread c t

theorem Anchor.one_le (h : Anchor R χ c τ) : 1 ≤ R := le_trans (mod_cast NeZero.one_le) h.size

theorem Anchor.mono (h : Anchor R χ c τ) (l : R ≤ R') : Anchor R' χ c τ :=
  ⟨h.1.mono l, h.2.trans l, h.3, h.4.trans l, fun a b => (h.5 a b).imp (·.mono l) (.imp_left (·.mono l))⟩

theorem Anchor.integral_le (h : Anchor R χ c τ) {g : ℝ → ℝ} (m : Measurable g) (K0 : 0 ≤ K)
    (l : ∀ t ∈ c.times N.mod, (c.ball N t).Spaced R → √(1 + spread c t) * |g t| ≤ K) :
    ∃ T, HasTotal (fun t => (along χ c t - (Iic τ).indicator 1 t) * g t) 0 T ∧ |T| ≤ 4 * K * (c.z + stay N R c) := by
  have i : Integrable ((heights N R c).indicator fun _ => (1 : ℝ)) := (integrable_indicator_iff measurableSet_heights).2 (integrableOn_const volume_heights)
  have i0 := indicator_nonneg (s := heights N R c) fun _ _ => zero_le_one' ℝ
  have b (t) : ‖(along χ c t - (Iic τ).indicator 1 t) * g t‖ ≤ K * ((heights N R c).indicator (fun _ => 1) t + twoSidedDecay c t) := by
    by_cases e : along χ c t = (Iic τ).indicator 1 t
    · simpa [e] using mul_nonneg K0 (add_nonneg (i0 t) twoSidedDecay_nonneg)
    have m : t ∈ c.times N.mod := by_contra fun m => e (by rw [along_of_notMem m, indicator_of_notMem (s := Iic τ) fun l => m (c.isLowerSet_times _ (mem_Iic.1 l) h.mem)])
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (abs_sub_le_of_nonneg_of_le (h.1.along_mem c t).1 (h.1.along_mem c t).2
      (indicator_nonneg (by simp) t) (indicator_le_self' (by simp) t))).trans ?_
    rcases h.apart m (by rwa [along_of_mem m] at e) with a | a
    · grw [indicator_of_mem (show t ∈ heights N R c from ⟨m, a⟩), ← twoSidedDecay_nonneg, add_zero, mul_one, ← l t m a.shapeLE.spaced]
      exact le_mul_of_one_le_left (abs_nonneg _) (by simpa using spread_nonneg c t)
    · grw [← i0, zero_add]
      exact abs_le_of_sqrt_one_add_spread_mul_le (l t m a.1) a.2
  have j := (i.add (integral_twoSidedDecay c).1).const_mul K
  refine ⟨_, hasTotal_integral (j.mono' (((h.1.antitone c).measurable.sub (measurable_one.indicator measurableSet_Iic)).mul m).aestronglyMeasurable (.of_forall b)),
    (norm_integral_le_of_norm_le j (.of_forall b)).trans ?_⟩
  rw [integral_const_mul, integral_add' i (integral_twoSidedDecay c).1, (integral_twoSidedDecay c).2, integral_indicator_const _ measurableSet_heights, ← stay_eq, smul_eq_mul]
  linarith [mul_nonneg K0 (stay_nonneg (N := N) (R := R) (c := c))]

variable (n) in
theorem anchor_half : ∃ k J, Pol J ∧ ∀ {N R c τ} {χ : AtomicBall n N → ℝ}, Anchor R χ c τ → ∀ {φ : Test (Fin n) ℝ}, N.Fits φ →
    HasTotal (fun t => along χ c t * c.mass N.mod t φ) (φ 0) (half χ φ c) ∧ |half χ φ c - c.before N.mod τ φ| ≤ J R * φ.seminorm k * (c.z + stay N R c) := by
  obtain ⟨k, C, l⟩ := mass_le n
  refine ⟨k, _, (Bounded.const 4).mul (pol_id.big.pow C), fun {N R c τ χ} h φ f => ?_⟩
  obtain ⟨T, a, b⟩ := h.integral_le (c.measurable_mass N.mod φ) (mul_nonneg (pow_pos (big_pos R) C).le (φ.seminorm_nonneg k))
    fun t m s => by simpa only [sqrt_trace, c.mass_eq_ball N m f] using l s h.size φ
  have d : HasTotal (fun t => along χ c t * c.mass N.mod t φ) (φ 0) _ := (a.add (hasTotal_before h.mem φ)).congr (fun t => by ring) (zero_add _) rfl
  rw [half, total_of_hasTotal (F := (·.mass φ)) (d.congr (fun t => ?_) rfl rfl) (by rw [h.1.zero c.dim_ne_zero, one_mul, mass_zero])]
  · exact ⟨d, by rwa [add_sub_cancel_right, mul_assoc 4]⟩
  by_cases m : t ∈ c.times N.mod
  exacts [by rw [c.mass_eq_ball N m f], by simp [along_of_notMem m]]

variable (n) in
theorem anchor_hodge : ∃ k J, Pol J ∧ ∀ {N R c τ} {χ : AtomicBall n N → ℝ}, Anchor R χ c τ → ∀ φ : 𝓢(Euc (Fin n), ℝ),
    HasTotal (fun t => along χ c t * (c.ball N t).zeroMass φ) (φ 0) (hodge χ φ c) ∧ |hodge χ φ c - φ 0 * τ| ≤ J R * Schwartz.size k φ * (c.z + stay N R c) := by
  obtain ⟨k, C, p, l⟩ := zeroMass_le n
  refine ⟨k, _, (Bounded.const (4 * C)).mul ((Bounded.const 1).add (pol_id.pow 2)), fun {N R c τ χ} h φ => ?_⟩
  have s := Schwartz.size_nonneg k φ
  obtain ⟨T, a, b⟩ := h.integral_le (measurable_zeroMass c N φ) (mul_nonneg p.le s) fun t _ _ => sqrt_trace c N t ▸ (l _ φ).1
  have e (t) : ‖(Iic τ).indicator (fun t => (c.ball N t).zeroMass φ - φ 0) t‖ ≤ C * Schwartz.size k φ * (R ^ 2 * twoSidedDecay c t) := by
    by_cases m : t ∈ Iic τ
    · grw [indicator_of_mem m, ← spread_le_sq_mul_of_spread_le h.one_le ((spread_mono c m).trans h.radius), ← sqrt_trace c N]
      exact (l _ φ).2
    · have := twoSidedDecay_nonneg (c := c) (t := t)
      rw [indicator_of_notMem m, norm_zero]; positivity
  have j := ((integral_twoSidedDecay c).1.const_mul (R ^ 2)).const_mul (C * Schwartz.size k φ)
  have i := hasTotal_integral (j.mono' (((measurable_zeroMass c N φ).sub_const _).indicator measurableSet_Iic).aestronglyMeasurable (.of_forall e))
  have d : HasTotal (fun t => along χ c t * (c.ball N t).zeroMass φ) (φ 0) _ := ((a.add i).add ((hasTotal_step τ).mul (φ 0))).congr
    (fun t => by by_cases m : t ≤ τ <;> simp [m, sub_mul]) (by simp) rfl
  rw [hodge, total_of_hasTotal (F := (·.zeroMass φ)) d (by rw [h.1.zero c.dim_ne_zero, one_mul, zeroMass_zero]), add_sub_cancel_right]
  refine ⟨d, (norm_add_le_of_le (E := ℝ) b (norm_integral_le_of_norm_le j (.of_forall e))).trans ?_⟩
  rw [integral_const_mul, integral_const_mul, (integral_twoSidedDecay c).2]
  linear_combination 4 * C * Schwartz.size k φ * R ^ 2 * stay_nonneg (N := N) (R := R) (c := c)

variable (n) in
theorem anchor_of_height : ∃ J, Pol J ∧ ∀ {N R c τ} {χ : AtomicBall n N → ℝ}, Cut R χ → N.size ≤ R → τ ∈ heights N R c → Anchor (J R) χ c τ := by
  obtain ⟨C, hC⟩ := exists_heightLE_of_density n
  refine ⟨_, ((pol_id.max ((pol_id.pow n).max ((pol_id.pow n).mul (pol_id.pow n)))).big.pow C).max (pol_id.max ((Bounded.const (n : ℝ)).mul pol_id).sqrt),
    fun {N R c τ χ} h l m => ⟨h.mono (by simp), l.trans (by simp), m.1, le_trans ?_ (le_sup_right.trans le_sup_right), fun {t} ht ne => .inl (HeightLE.mono ?_ le_sup_left)⟩⟩
  · rw [← sqrt_trace c N]
    exact sqrt_le_sqrt ((Finset.sum_le_card_nsmul _ _ R fun i _ => by simpa using m.2.blurLE (Pi.single i 1)).trans (by simp))
  obtain ⟨a, b, d⟩ := by simpa only [max_le_iff] using le_big (max R (max (R ^ n) (R ^ n * R ^ n)))
  have p := (c.ball N t).density_nonneg
  have := hC N _ (two_le_big _) (l.trans a) c ⟨τ, m.1, m.2.mono a⟩ t ht
  by_cases le : t ≤ τ
  · exact this ((h.mono a).lower (by simpa [le] using ne)) (((precedes m.1 le).density_le.trans (m.2.shapeLE.density_le l)).trans d)
  · exact this (m.2.shapeLE.le_density.trans (mul_le_mul b (precedes ht (le_of_not_ge le)).density_le (density_nonneg _) (big_pos _).le))
      ((h.mono a).upper (by simpa [le] using ne))

variable (n) in
theorem exists_anchor : ∃ J, Pol J ∧ ∀ {N R c} {χ : AtomicBall n N → ℝ}, Cut R χ → N.size ≤ R → c ∈ OmegaStar N R →
    ∃ τ, Anchor (J R) χ c τ ∧ (c.ball N τ).Spaced (J R) ∧ ((c.ball N τ).Spans (J R) ∨ spread c τ = 1) := by
  obtain ⟨C, hC⟩ := exists_shapeLE_of_density n
  obtain ⟨J, bJ, hJ⟩ := anchor_of_height n
  have b := pol_id.max ((pol_id.max ((pol_id.pow n).max ((pol_id.pow n).mul (pol_id.pow n)))).big.pow C)
  refine ⟨_, b.max (bJ.app b), fun {N R c χ} h l ⟨t₀, m₀, s₁⟩ => ?_⟩
  obtain ⟨l₁, l₂, l₃⟩ := by simpa only [max_le_iff] using le_big (max R (max (R ^ n) (R ^ n * R ^ n)))
  have two := two_le_big (max R (max (R ^ n) (R ^ n * R ^ n)))
  generalize big (max R (max (R ^ n) (R ^ n * R ^ n))) = r at *
  have shape (t m a b) := (hC N _ two (l.trans l₁) c ⟨t₀, m₀, s₁.mono l₁⟩ t m a b).mono (le_max_right R _)
  have le := le_max_left R (r ^ C)
  generalize max R (r ^ C) = R' at *
  by_cases e : c ∈ Omega N R'
  · obtain ⟨τ, m⟩ := e
    have s := m.2.shapeLE.mono (le_max_left _ (J R'))
    exact ⟨τ, (hJ (h.mono le) (l.trans le) m).mono le_sup_right, s.spaced, .inl s.spans⟩
  have s₀ := s₁.mono le
  have o := s₀.one_le
  have wide {t} (m : t ∈ c.times N.mod) (s : (c.ball N t).ShapeLE R') : 1 < spread c t := lt_of_not_ge fun l => e ⟨t, m, s.heightLE fun ξ => by
    obtain ⟨A, a⟩ := exists_gram (blur_nonneg c t)
    grw [← o, ← sqrt_le_one.1 l, Entry.q'_ball, a, quad_gram, Matrix.trace_mul_comm, Matrix.trace, Finset.sum_mul]
    exacts [Finset.sum_le_sum fun i _ => (sq _).ge.trans (dot_sq_le_dot (A i) ξ), dot_nonneg ξ, dot_nonneg ξ]⟩
  have s : 0 < c.z := c.z_nonneg.lt_of_ne' fun s => by have := wide m₀ s₀; norm_num [spread_of_sharp s] at this
  have m := mem_times_of_pos s N.mod
  obtain ⟨τ, one⟩ := exists_spread_eq_one s
  have after {t} (s : (c.ball N t).ShapeLE R') : τ < t := (spread_mono c).reflect_lt (one ▸ wide (m t) s)
  have early {t} (l : t ≤ t₀) := (precedes m₀ l).spaced (zero_le_one.trans o) s₀.spaced
  refine ⟨τ, .mono ⟨h.mono le, l.trans le, m τ, one ▸ o, fun {t} ht ne => .inr ?_⟩ le_sup_left, (early (after s₀).le).mono le_sup_left, .inr one⟩
  have lt : ¬t ≤ τ := fun a => (after (shape t ht ((h.mono l₁).lower (by simpa [a] using ne))
    (((precedes m₀ (a.trans (after s₀).le)).density_le.trans (s₁.density_le l)).trans l₃))).not_ge a
  refine ⟨(le_total t t₀).elim early fun a => (shape t ht ?_ ((h.mono l₁).upper (by simpa [lt] using ne))).spaced, one ▸ spread_mono c (le_of_not_ge lt)⟩
  exact s₁.le_density.trans (mul_le_mul l₂ (precedes ht a).density_le (density_nonneg _) (by linarith))

end Grand.HodgeSignConclusion
