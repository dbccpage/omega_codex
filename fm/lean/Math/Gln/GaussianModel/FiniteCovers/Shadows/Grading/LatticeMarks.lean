import Gln.GaussianModel.FiniteCovers.Shadows.Grading.Lattice
import Gln.GaussianModel.FiniteCovers.Averages.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Flatness

namespace FiniteCoverTheory.Shadows.Grading
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Set
variable {L : Lin} [World L] {y : L.SubspaceFlag} {B C ε : ℝ}

theorem moment_le (m : y.MomentLE C) : Integrable (fun x : ℝ => x ^ 4) y.law ∧ ∫ x, x ^ 4 ∂y.law ≤ |C| := by
  have n : 0 ≤ᵐ[y.law] fun x : ℝ => x ^ 4 := .of_forall fun x => show 0 ≤ x ^ 4 by positivity
  have i : Integrable (fun x : ℝ => x ^ 4) y.law := ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal n).2 (lt_of_le_of_lt m ENNReal.ofReal_lt_top)⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (abs_nonneg C), ofReal_integral_eq_lintegral_ofReal i n]
  exact ⟨i, le_trans m (ENNReal.ofReal_le_ofReal (le_abs_self C))⟩

theorem exists_rounding (C : ℝ) (pos : 0 < ε) : ∃ B ≥ (1 : ℝ), ∀ y : L.SubspaceFlag, y.In (Neutral ·) → y.MomentLE C →
    ∃ T z, RampLaws.Fits T B z ∧ z.In (Neutral ·) ∧ d2 y z ≤ ε := by
  obtain ⟨R, one, big⟩ : ∃ R ≥ (1 : ℝ), 4 * |C| ≤ R * ε ^ 2 :=
    ⟨max 1 (4 * |C| / ε ^ 2), le_max_left .., (div_le_iff₀ (by positivity)).1 (le_max_right ..)⟩
  have p := half_pos pos
  have r : 0 < R := by linarith
  have sc := score_round_of_nonneg p.le R
  have fin := finite_round p.le R
  refine ⟨R + ε, by linarith, fun y n m => ?_⟩
  have k := n.comp ⟨Class.bot _, Class.top _, Class.inf _, Class.sup _⟩ sc
  refine ⟨fin.toFinset, y.comp _ sc, ⟨by linarith, fun τ t => ?_, y.lawSupportedIn_comp sc (Finset.measurableSet _) (by simp), fun t => (k t).1⟩, k, ?_⟩
  · obtain ⟨x, rfl⟩ := fin.mem_toFinset.1 t
    obtain ⟨a, b⟩ := round_mem p R x
    exact ⟨by linarith [le_max_right (min x R) (-R)], b.trans (max_le (by linarith [min_le_right x R]) (by linarith))⟩
  obtain ⟨i, l⟩ := moment_le m
  have b (x) : R * (Flag.round (ε / 2) R x - x) ^ 2 ≤ R * ε ^ 2 / 2 + 2 * x ^ 4 := by
    have c : R * (max (min x R) (-R) - x) ^ 2 ≤ x ^ 2 * x ^ 2 := by
      obtain a | a := le_total R x
      · rw [min_eq_right a, max_eq_left (by linarith)]; exact mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg _) (sq_nonneg _)
      obtain b | b := le_total x (-R)
      · rw [min_eq_left a, max_eq_right b]; exact mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg _) (sq_nonneg _)
      · rw [min_eq_left a, max_eq_left b]; linarith [mul_self_nonneg (x ^ 2)]
    obtain ⟨a, b⟩ := round_mem p R x
    generalize Flag.round (ε / 2) R x = u, max (min x R) (-R) = w at *
    linarith [mul_nonneg r.le (sq_nonneg (u - 2 * w + x)),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.2 b) (show w - u ≤ ε / 2 by linarith) 2) r.le]
  have j := integral_mono_of_nonneg (μ := y.law) (.of_forall fun x => mul_nonneg r.le (sq_nonneg (Flag.round (ε / 2) R x - x)))
    ((integrable_const (R * ε ^ 2 / 2)).add (i.const_mul 2)) (.of_forall b)
  rw [integral_add' (integrable_const _) (i.const_mul 2), integral_const_mul, integral_const_mul, ← d2_comp_sq y sc, integral_const, Flag.law_univ] at j
  simp only [rk_top, Nat.card_unique, Nat.cast_one, one_smul] at j
  rw [d2_comm]
  exact le_of_sq_le_sq (le_of_mul_le_mul_left (by linarith) r) pos.le

variable [Sheaves L] [Places L] {Ω : SubField L}

theorem response_sub_response_shade {T V a} {v : L.Place} (h : RampLaws.Fits T B y) (o : HasOrder v V a) (p : 0 < a) (A : L.SubspaceFlag) :
    response v a y A - response v a y (shade Ω A) = 2 * B * surplus Ω (imAt v (2 * B * a) (rampSheaf V T B y)) A := by
  have q := h.pos
  rw [h.imAt_eq o p (by positivity) le_rfl, show B - 2 * B * a / (2 * a) = 0 by rw [sub_eq_zero]; field_simp]
  have e := RampLaws.response_ind_eq_lenIn_ramp v p q h.bounded
  rw [mul_right_comm] at e
  generalize RampLaws.rampFlag v (2 * B * a) a y 0 = H at e
  have m (z : L.SubspaceFlag) := (z.map (redMap v _)).integrates_meanOn H
  refine (((integrates_rampPairing v a y A).sub (integrates_rampPairing v a y (shade Ω A))).unique ((((m A).sub (m (shade Ω A))).mul (2 * B)).sub
    (((A.integrates_meanOn ⊤).sub ((shade Ω A).integrates_meanOn ⊤)).mul B)) fun t => ?_).trans (by simp [surplus, meanOn_top])
  simp only [e, RampLaws.lenIn, map_apply, redMap_apply, inf_top_eq, inf_comm H]; ring

theorem specialise [Integers.Large L] (h : Closure Ω) (Z : Flow) (C : ℝ) (pos : 0 < ε) : ∃ δ > 0,
    ∀ (P : Probe L Z) (m : Z → L.SubspaceFlag) (A : L.SubspaceFlag), P.Over Ω → ddeg P.J ≤ C → SqMeasurable m → (∀ ζ, (m ζ).In (Neutral ·)) →
      (∀ ζ, (m ζ).MomentLE C) → A.height ≤ .ofReal δ → d2 A (shade Ω A) ≤ C →
        ∫ v, max (response v (order P.J v) (m (P.ζ v)) A - response v (order P.J v) (m (P.ζ v)) (shade Ω A)) 0 ∂P.μ ≤ ε := by
  obtain ⟨K, k, c⟩ : ∃ K > 0, C ≤ K := ⟨max 1 C, by positivity, le_max_right ..⟩
  obtain ⟨B, one, round⟩ := exists_rounding (L := L) C (show 0 < ε / (4 * K ^ 2) by positivity)
  have b : 0 < 2 * B := by positivity
  have p : 0 < ε / (8 * B * K) := by positivity
  obtain ⟨δ, q, small⟩ := surplus_small h Z C (c := 2 * B) (by linarith) p
  refine ⟨δ, q, fun P m A o deg meas neutral moment low near => ?_⟩
  choose T z fits const close using fun ζ => round _ (neutral ζ) (moment ζ)
  have bdd : BddFlags m := ⟨meas, √(1 + |C|), fun ζ => Real.le_sqrt_of_sq_le <| by
    obtain ⟨i, l⟩ := moment_le (moment ζ)
    refine (norm_sq _).trans_le ((integral_mono (m ζ).integrable_sq ((integrable_const 1).add i) fun x => show x ^ 2 ≤ 1 + x ^ 4 by
      linarith [sq_nonneg (x ^ 2 - 1), sq_nonneg x]).trans ?_)
    rw [integral_add' (integrable_const 1) i]; simpa using l⟩
  obtain ⟨g, t⟩ := SlidingFunctions.Averages.exists_samples bdd P.μ P.measurable
  obtain ⟨n, t⟩ := (t.eventually_le_const (show 0 < ε / (4 * K) by positivity)).exists
  generalize g n = g at t
  have rare := small P _ A o deg (Reduced.glue (G := fun ζ v => imAt v (2 * B * order P.J v) (rampSheaf P.J (T ζ) B (z ζ))) b
    (fun ζ => ⟨rampSheaf P.J (T ζ) B (z ζ), Class.finsetSup _ fun τ t => Class.inf _ (P.sheaves_sheaf (h.const (const ζ τ)))
      (P.isDiv_self.smul (sub_nonneg.2 ((fits ζ).bound τ t).2)).sheaves, .of_forall fun _ => rfl⟩) g) low near
  obtain ⟨S, sub, s, e⟩ := exists_measurable_superset P.μ
    {v | ε / (8 * B * K) < surplus Ω (imAt v (2 * B * order P.J v) (rampSheaf P.J (T (g (P.ζ v))) B (z (g (P.ζ v))))) A}
  replace rare : P.μ.real S ≤ ε / (8 * B * K) := (congrArg ENNReal.toReal e).trans_le rare
  have i : Integrable (fun v => d2 (m (g (P.ζ v))) (m (P.ζ v)) * K) P.μ := by
    have := P.measurable
    have := g.measurable
    exact BddReal.integrable (by fun_prop)
  have i' := integrable_const (μ := P.μ) (ε / (4 * K ^ 2) * K + 2 * B * (ε / (8 * B * K)))
  have j := (integrable_const (μ := P.μ) (2 * B * K)).indicator s
  refine (integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _) ((i.add i').add j) (P.ae_good.mono fun v good => ?_)).trans ?_
  · simp only [Pi.add_apply]
    refine max_le ?_ (add_nonneg (add_nonneg (mul_nonneg (d2_nonneg ..) k.le) (by positivity)) (indicator_nonneg (fun _ _ => by positivity) _))
    have four := (le_of_abs_le (response_four_point v (order P.J v) (m (P.ζ v)) (z (g (P.ζ v))) A (shade Ω A))).trans
      ((mul_le_mul_of_nonneg_left (near.trans c) (rampDist_nonneg ..)).trans (mul_le_mul_of_nonneg_right ((rampDist_le_l2Dist ..).trans
        ((d2_triangle _ (m (g (P.ζ v))) _).trans (add_le_add (d2_comm ..).le (close _)))) k.le))
    have e := response_sub_response_shade (Ω := Ω) (fits (g (P.ζ v))) good.hasOrder good.pos A
    by_cases u : v ∈ S
    · have := e.trans_le (mul_le_mul_of_nonneg_left ((meanOn_red_sub_le ..).trans (near.trans c)) b.le)
      rw [indicator_of_mem u]; linarith [mul_pos b p]
    · have := e.trans_le (mul_le_mul_of_nonneg_left (not_lt.1 fun l => u (sub l)) b.le)
      rw [indicator_of_notMem u]; linarith
  rw [integral_add' (i.add i') j, integral_add' i i', integral_mul_const, integral_const, integral_indicator_const _ s, P.mass, smul_eq_mul, smul_eq_mul]
  grw [t, deg, c, rare]
  apply le_of_eq; field_simp; ring

end FiniteCoverTheory.Shadows.Grading
