import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.UnitaryFrames
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.SecondJets

noncomputable section

set_option maxSynthPendingDepth 3

namespace FormsAsCovers.Infinity.Unit

open Set Filter Topology Real

variable {n : ℕ} {x : Point n}

structure Chart (x : Point n) where
  sec : Coords n → Point n
  turn : Coords n → Vec n ≃ₗ[ℂ] Vec n
  sec_smooth : ContDiffAt ℝ 2 sec (coords x)
  smooth : ContDiffAt ℝ 2 (fun w : Coords n × Coords n => move (turn w.1) (sec w.2)) (coords x, coords x)
  sec_self : sec (coords x) = x
  turn_self : ∀ y, move (turn (coords x)) y = y
  turn_sec : ∀ z, turn z (sec z).2.1 = x.2.1
  turn_le : ∀ᶠ z in 𝓝 (coords x), ∀ v, ‖turn z v‖ ≤ 2 * ‖v‖ ∧ ‖v‖ ≤ 2 * ‖turn z v‖
  orbit : ∀ᶠ z in 𝓝 (coords x), ∀ y, y.2.1 ≠ 0 → coords y = z → ∃ c d : ℂ, ‖c * d‖ = 1 ∧ sec z = rescale c d y

theorem move_eq (U : Vec n ≃ₗ[ℂ] Vec n) (y : Point n) : move U y = (fun i k => U (fun a => y.1 a k) i, U y.2.1, y.2.2) := by
  refine Prod.ext (funext₂ fun i k => ?_) rfl
  have := mulVec_move U y (Pi.single k 1)
  simp only [Matrix.mulVec_single_one] at this
  exact congrFun this i

theorem exists_section {i k} (hi : x.2.1 i ≠ 0) (hk : x.2.2 k ≠ 0) : ∃ sec : Coords n → Point n, ContDiffAt ℝ 2 sec (coords x) ∧ sec (coords x) = x ∧ (∀ z, (sec z).2.1 i = x.2.1 i) ∧
    ∀ᶠ z in 𝓝 (coords x), ∀ y, y.2.1 ≠ 0 → coords y = z → ∃ c d : ℂ, ‖c * d‖ = 1 ∧ sec z = rescale c d y := by
  let sec (z : Coords n) : Point n := (z.1, fun a => x.2.1 a + (x.2.1 i * z.2.1 a i - x.2.1 a * z.2.1 i i) * (z.2.1 i i)⁻¹,
    fun a => (√(z.2.1 i i * z.2.2 k k).re / ‖x.2.1 i * x.2.2 k‖) • (x.2.2 k * z.2.2 a k * (z.2.2 k k)⁻¹))
  have l0 {y : Point n} (h : y.2.1 i ≠ 0) : (len y.2.1 : ℂ) ≠ 0 := mod_cast (len_pos fun e => h (congrFun e i)).ne'
  have prod {y : Point n} (h : y.2.1 i ≠ 0) : ((coords y).2.1 i i * (coords y).2.2 k k).re = ‖y.2.1 i * y.2.2 k‖ ^ 2 := by
    rw [← Complex.ofReal_re (_ ^ 2), Complex.ofReal_pow, ← Complex.mul_conj']; congr 1; have := l0 h; simp [coords]; field_simp
  have eq {y : Point n} (h : y.2.1 i ≠ 0) (h' : y.2.2 k ≠ 0) : sec (coords y) = rescale (x.2.1 i / y.2.1 i) ((‖y.2.1 i * y.2.2 k‖ / ‖x.2.1 i * x.2.2 k‖) • (x.2.2 k / y.2.2 k)) y := by
    have := l0 h; have := star_ne_zero.2 h; have := star_ne_zero.2 h'
    simp only [sec, prod h]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ext a <;> simp only [coords, rescale, Pi.smul_apply, smul_eq_mul, smul_mul_assoc]
    · field_simp; ring
    · congr 1
      · rw [sqrt_sq (norm_nonneg _)]
      · field_simp
  have ne : ((coords x).2.1 i i * (coords x).2.2 k k).re ≠ 0 := by rw [prod hi]; simp [hi, hk]
  have n1 : (coords x).2.1 i i ≠ 0 := fun e => by simp [e] at ne
  have n2 : (coords x).2.2 k k ≠ 0 := fun e => by simp [e] at ne
  have s1 (a b) : ContDiffAt ℝ 2 (fun z : Coords n => z.2.1 a b) (coords x) := by fun_prop
  have s2 (a b) : ContDiffAt ℝ 2 (fun z : Coords n => z.2.2 a b) (coords x) := by fun_prop
  refine ⟨sec, contDiffAt_fst.prodMk (.prodMk (contDiffAt_pi.2 fun a => ?_) (contDiffAt_pi.2 fun a => ?_)), by rw [eq hi hk]; simp [hi, hk, rescale], by simp [sec], ?_⟩
  · exact contDiffAt_const.add (((contDiffAt_const.mul (s1 a i)).sub (contDiffAt_const.mul (s1 i i))).mul ((s1 i i).inv n1))
  · exact (((Complex.reCLM.contDiff.comp_contDiffAt _ ((s1 i i).mul (s2 k k))).sqrt ne).div_const _).smul ((contDiffAt_const.mul (s2 a k)).mul ((s2 k k).inv n2))
  filter_upwards [(s1 i i).continuousAt.eventually_ne n1, (s2 k k).continuousAt.eventually_ne n2]
  rintro _ a b y - rfl
  have a : y.2.1 i ≠ 0 := fun e => a (by simp [coords, e])
  have b : y.2.2 k ≠ 0 := fun e => b (by simp [coords, e])
  refine ⟨_, _, ?_, eq a b⟩
  simp only [norm_mul, norm_smul, norm_div, norm_norm]; field_simp

theorem exists_chart (hp : x.2.1 ≠ 0) (hα : x.2.2 ≠ 0) : Nonempty (Chart x) := by
  obtain ⟨i, hi : x.2.1 i ≠ 0⟩ := Function.ne_iff.1 hp; obtain ⟨k, hk⟩ := Function.ne_iff.1 hα
  obtain ⟨sec, s, self, same, orbit⟩ := exists_section hi hk
  obtain ⟨B, hB⟩ : ∃ B : Coords n → Vec n ≃ₗ[ℂ] Vec n, ∀ z v, B z v = v + v i • (x.2.1 i)⁻¹ • (x.2.1 - (sec z).2.1) :=
    ⟨fun z => .transvection (f := .proj i) (v := (x.2.1 i)⁻¹ • (x.2.1 - (sec z).2.1)) (by simp [same]), fun _ _ => rfl⟩
  refine ⟨sec, B, s, ?_, self, fun y => by simp [move_eq, hB, self], fun z => by simp [hB, same, hi], ?_, orbit⟩
  · have : ContDiff ℝ 2 fun w : Point n × Point n => ((fun a k => w.2.1 a k + w.2.1 i k * ((x.2.1 i)⁻¹ * (x.2.1 a - w.1.2.1 a)),
        fun a => w.2.2.1 a + w.2.2.1 i * ((x.2.1 i)⁻¹ * (x.2.1 a - w.1.2.1 a)), w.2.2.2) : Point n) := by fun_prop
    refine (this.comp_contDiffAt _ (s.prodMap s)).congr_of_eventuallyEq (.of_forall fun w => ?_)
    simp only [move_eq, hB]; rfl
  filter_upwards [(((continuousAt_const (y := x.2.1)).sub s.continuousAt.snd.fst).const_smul (x.2.1 i)⁻¹).norm.eventually_le_const (u := 1 / 2) (by simp [self])] with z l v
  have : ‖v i • (x.2.1 i)⁻¹ • (x.2.1 - (sec z).2.1)‖ ≤ ‖v‖ * (1 / 2) := (norm_smul_le _ _).trans (mul_le_mul (norm_le_pi_norm v i) l (norm_nonneg _) (norm_nonneg _))
  rw [hB]; generalize v i • (x.2.1 i)⁻¹ • (x.2.1 - (sec z).2.1) = u at this
  constructor <;> linarith [norm_add_le v u, norm_le_add_norm_add v u, norm_nonneg v]

theorem exists_pull {W E : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E] {F : W × W → E} {z : W} (s : ContDiffAt ℝ 2 F (z, z)) :
    ∃ C > 0, ∃ N ∈ 𝓝 z, ∀ a ∈ N, ∀ {Y : Type} (u : Y → W), (∀ y, u y ∈ N) → ∀ {δ : Y → E} {f ε}, Jet δ f ε → (∀ y, δ y = F (a, u y) - F (a, a)) → Jet (fun y => u y - a) f (ε * C) := by
  have s1 := s.fderiv_right (m := 1) (by norm_num)
  obtain ⟨B, b1, b2⟩ := ((eventually_gt_atTop ‖fderiv ℝ F (z, z)‖).and (eventually_gt_atTop ‖fderiv ℝ (fderiv ℝ F) (z, z)‖)).exists
  have b0 := (norm_nonneg _).trans_lt b1
  obtain ⟨r, r0, ev⟩ := Metric.nhds_basis_ball.eventually_iff.1 ((s.eventually (by simp)).and ((s1.continuousAt.norm.eventually_le_const b1).and
    ((s1.fderiv_right (m := 0) (by norm_num)).continuousAt.norm.eventually_le_const b2)))
  refine ⟨1 + B + B ^ 2, by positivity, _, Metric.ball_mem_nhds z r0, fun a ha Y u hu δ f ε ⟨c, ℓ, h1, h2, h3⟩ e => ?_⟩
  have e0 := (abs_nonneg _).trans h1
  have le : ε ≤ ε * (1 + B + B ^ 2) := le_mul_of_one_le_right e0 (by nlinarith)
  have mem {b} (hb : b ∈ Metric.ball z r) : (a, b) ∈ Metric.ball (z, z) r := by rw [← ball_prod_same]; exact ⟨ha, hb⟩
  refine ⟨c, ℓ ∘L fderiv ℝ F (a, a) ∘L .inr ℝ _ _, h1.trans le, ?_, fun y => ⟨(h3 y).1.trans le, ?_⟩⟩
  · grw [ContinuousLinearMap.opNorm_comp_le, ContinuousLinearMap.opNorm_comp_le, ContinuousLinearMap.norm_inr_le_one, h2, (ev (mem ha)).2.1]; gcongr; nlinarith
  have t1 := (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le (fun _ m => (ev m).1.differentiableAt (by simp)) (fun _ m => (ev m).2.1) (mem ha) (mem (hu y))
  have t2 := taylor_two (convex_ball _ _) (fun _ m => (ev m).1) (fun _ m => (ev m).2.2) (mem ha) (mem (hu y))
  simp only [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), ← e] at t1 t2
  have t3 := (h3 y).2; grw [t1] at t3
  refine (le_of_eq_of_le ?_ ((abs_add_le _ _).trans (add_le_add t3 (ℓ.le_of_opNorm_le_of_le h2 t2)))).trans (by nlinarith [mul_nonneg e0 (sq_nonneg ‖u y - a‖)])
  congr 1; rw [ℓ.map_sub]; simp [-map_sub]

theorem smooth_len {p : Vec n} (ne : p ≠ 0) : ContDiffAt ℝ 2 (fun p => log (len p)) p :=
  ((ContDiff.sum fun i _ => (contDiff_apply ℝ ℂ i).norm_sq ℝ).contDiffAt.sqrt (len_sq p ▸ (pow_pos (len_pos ne) 2).ne')).log (len_pos ne).ne'

theorem log_len_rescale {c d : ℂ} (h : ‖c * d‖ = 1) {y : Point n} (ne : y.2.1 ≠ 0) : log (len (rescale c d y).2.1) = log ‖c‖ + log (len y.2.1) := by
  rw [rescale, len_smul, log_mul (norm_ne_zero_iff.2 (left_ne h)) (len_pos ne).ne']

theorem continuousAt_coords (ne : x.2.1 ≠ 0) : ContinuousAt coords x := by
  have : Continuous (len (n := n)) := by unfold len; fun_prop
  have z : (len x.2.1 : ℂ) ^ 2 ≠ 0 := mod_cast (pow_pos (len_pos ne) 2).ne'
  unfold coords; fun_prop (disch := exact z)

end FormsAsCovers.Infinity.Unit
