import Gln.ForMathlib.Analysis.Integral.Semicontinuous
import Gln.ForMathlib.Complex.Plurisubharmonic.Defs
import Gln.ForMathlib.Complex.Levi.Holomorphic

open Filter Topology Set Metric Real InnerProductSpace

namespace SeveralVariables

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [NormedAddCommGroup F] [NormedSpace ℂ F] {w w₁ w₂ : E → EReal}
  {φ : E → ℝ} {z : E} {U V : Set E}

theorem _root_.InnerProductSpace.HarmonicAt.exists_analyticAt_re_eq {h : ℂ → ℝ} {z : ℂ}
    (hh : HarmonicAt h z) : ∃ F : ℂ → ℂ, AnalyticAt ℂ F z ∧ (fun t ↦ (F t).re) =ᶠ[𝓝 z] h := by
  obtain ⟨r, hr, on_ball⟩ := eventually_nhds_iff_ball.1 hh.eventually
  obtain ⟨F, hF, eq⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq on_ball
  exact ⟨F, hF z (mem_ball_self hr), eq.eventuallyEq_of_mem (ball_mem_nhds z hr)⟩

theorem _root_.InnerProductSpace.HarmonicAt.add_mul_norm_sq {h : ℂ → ℝ} {z : ℂ}
    (hh : HarmonicAt h z) (c : ℝ) : ContDiffAt ℝ 2 (fun t ↦ h t + c * ‖t‖ ^ 2) z ∧
      leviFormDiag (fun t ↦ h t + c * ‖t‖ ^ 2) z 1 = c := by
  obtain ⟨F, hF, eq⟩ := hh.exists_analyticAt_re_eq
  have square : ContDiffAt ℝ 2 (fun t : ℂ ↦ c * ‖t‖ ^ 2) z :=
    contDiffAt_const.mul (contDiffAt_id.norm_sq ℂ)
  exact ⟨hh.1.add square, by simp [leviFormDiag_add hh.1 square, leviFormDiag_const_mul,
    leviFormDiag_norm_sq_id, ← leviFormDiag_congr eq, leviFormDiag_re hF]⟩

theorem laplacianGE_coe {u : ℂ → ℝ} (hu : ContDiffAt ℝ 2 u 0) :
    LaplacianGE (u ·) (leviFormDiag u 0 1) := by
  intro h hh b lt le eq
  obtain ⟨smooth, levi⟩ := hh.add_mul_norm_sq b
  have le_b : leviFormDiag u 0 1 ≤ b :=
    (leviFormDiag_le_leviFormDiag_of_eventuallyLE hu smooth
      (le.mono fun _ ↦ EReal.coe_le_coe_iff.1) (by simpa using eq) 1).trans_eq levi
  exact lt.not_ge le_b

theorem laplacianGE_const (a : EReal) : LaplacianGE (fun _ ↦ a) 0 := by
  rintro h hh b neg le rfl
  exact laplacianGE_coe contDiffAt_const h hh b (by simpa) le rfl

namespace LaplacianGE

variable {u v : ℂ → EReal} {c c' : ℝ}

theorem of_eq_bot (bot : u 0 = ⊥) : LaplacianGE u c := by simp [LaplacianGE, bot]

theorem mono (hu : LaplacianGE u c) (le : c' ≤ c) : LaplacianGE u c' :=
  fun h hh b lt ↦ hu h hh b (lt.trans_le le)

theorem of_eventuallyLE (hu : LaplacianGE u c) (le : u ≤ᶠ[𝓝 0] v) (eq : u 0 = v 0) :
    LaplacianGE v c :=
  fun h hh b lt above ↦ eq ▸ hu h hh b lt (le.trans above)

theorem add (hu : LaplacianGE u c) {g q : ℂ → ℝ} (hg : HarmonicAt g 0) (hq : ContinuousAt q 0) :
    LaplacianGE (fun t ↦ u t + (g t + q t * ‖t‖ ^ 2 : ℝ)) (c + q 0) := by
  intro h hh b lt above eq
  obtain ⟨b', lt_b', b'_lt⟩ := exists_between (sub_lt_iff_lt_add.2 lt)
  refine hu (h - g) (hh.sub hg) b' b'_lt ?_ (by simp [← eq, EReal.add_sub_cancel_right])
  filter_upwards [above, (hq.const_sub b).eventually_lt_const lt_b'] with t le near
  refine (EReal.addLECancellable_coe _).add_le_add_iff_right.1 (le.trans (EReal.coe_le_coe ?_))
  rw [Pi.sub_apply]
  linear_combination ‖t‖ ^ 2 * near.le

theorem const_mul (hu : LaplacianGE u c) {a : ℝ} (ha : 0 ≤ a) :
    LaplacianGE (fun t ↦ a * u t) (a * c) := by
  obtain rfl | pos := ha.eq_or_lt
  · simpa using laplacianGE_const 0
  have cancel (x : EReal) : x = (a⁻¹ : ℝ) * (a * x) := by
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ pos.ne', EReal.coe_one, one_mul]
  intro h hh b lt above eq
  replace above : ∀ᶠ t in 𝓝 0, u t ≤ (a⁻¹ * h t + a⁻¹ * b * ‖t‖ ^ 2 : ℝ) :=
    above.mono fun t (le : a * u t ≤ _) ↦ by
      grw [cancel (u t), le, ← EReal.coe_mul, mul_add, mul_assoc]
  exact hu (a⁻¹ • h) hh.const_smul _ ((inv_mul_lt_iff₀ pos).2 lt) above
    ((cancel _).trans (congrArg _ eq))

end LaplacianGE

theorem PlurisubharmonicAt.comp {g : E' → E} {x : E'} (h : PlurisubharmonicAt w (g x))
    (hg : AnalyticAt ℂ g x) : PlurisubharmonicAt (w ∘ g) x :=
  ⟨h.1.comp hg.continuousAt, h.2,
    fun γ hγ centre ↦ h.laplacianGE (g ∘ γ) (hg.comp_of_eq hγ centre) (congrArg g centre)⟩

theorem PlurisubharmonicAt.of_eventuallyLE (h : PlurisubharmonicAt w₁ z)
    (hw₂ : UpperSemicontinuousAt w₂ z) (hle : ∀ᶠ y in 𝓝 z, w₁ y ≤ w₂ y) (heq : w₁ z = w₂ z) :
    PlurisubharmonicAt w₂ z where
  upperSemicontinuousAt := hw₂
  ne_top := heq ▸ h.ne_top
  laplacianGE | γ, hγ, rfl => (h.laplacianGE γ hγ rfl).of_eventuallyLE (hγ.continuousAt hle) heq

theorem PlurisubharmonicAt.congr (h : PlurisubharmonicAt w₁ z) (heq : w₁ =ᶠ[𝓝 z] w₂) :
    PlurisubharmonicAt w₂ z := by
  refine h.of_eventuallyLE (fun c hc ↦ ?_) heq.le heq.eq_of_nhds
  filter_upwards [h.upperSemicontinuousAt c (heq.eq_of_nhds.trans_lt hc), heq] with y hlt hy
  exact hy.symm.trans_lt hlt

theorem plurisubharmonicAt_const {c : EReal} (hc : c ≠ ⊤) : PlurisubharmonicAt (fun _ ↦ c) z :=
  ⟨upperSemicontinuousAt_const, hc, fun _ _ _ ↦ laplacianGE_const c⟩

theorem plurisubharmonicAt_coe [CompleteSpace E] (hφ : ContDiffAt ℝ 2 φ z)
    (nonneg : ∀ v, 0 ≤ leviFormDiag φ z v) : PlurisubharmonicAt (φ ·) z := by
  refine ⟨(continuous_coe_real_ereal.continuousAt.comp hφ.continuousAt).upperSemicontinuousAt,
    EReal.coe_ne_top _, ?_⟩
  rintro γ hγ rfl
  exact (laplacianGE_coe (hφ.comp 0 (hγ.contDiffAt.restrict_scalars ℝ))).mono
    ((nonneg _).trans_eq (leviFormDiag_comp_right hφ hγ 1).symm)

theorem plurisubharmonicAt_mul_norm_sq_sub {u : ℂ → ℝ} {z : ℂ} {b : ℝ} (hu : ContDiffAt ℝ 2 u z)
    (le : leviFormDiag u z 1 ≤ b) : PlurisubharmonicAt (fun t ↦ (b * ‖t‖ ^ 2 - u t : ℝ)) z := by
  obtain ⟨square, levi⟩ := by simpa using (harmonicAt_const (x := z) 0).add_mul_norm_sq b
  refine plurisubharmonicAt_coe (square.sub hu) fun v ↦ ?_
  rw [← mul_one v, ← smul_eq_mul, leviFormDiag_smul_right, leviFormDiag_sub square hu, levi]
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.2 le)

theorem PlurisubharmonicAt.const_mul (h : PlurisubharmonicAt w z) {c : ℝ} (hc : 0 ≤ c) :
    PlurisubharmonicAt (fun y ↦ c * w y) z := by
  have multiple : ContinuousAt (fun x : EReal ↦ c * x) (w z) :=
    EReal.Tendsto.const_mul tendsto_id (by simp) (by simp)
  exact ⟨multiple.comp_upperSemicontinuousAt h.1 (monotone_mul_left_of_nonneg (mod_cast hc)),
    by simp [EReal.mul_ne_top, hc, h.ne_top],
    fun γ hγ centre ↦ mul_zero c ▸ (h.laplacianGE γ hγ centre).const_mul hc⟩

theorem PlurisubharmonicAt.max (h₁ : PlurisubharmonicAt w₁ z) (h₂ : PlurisubharmonicAt w₂ z) :
    PlurisubharmonicAt (fun y ↦ max (w₁ y) (w₂ y)) z := by
  obtain hw₁ | hw₂ := max_choice (w₁ z) (w₂ z)
  · exact h₁.of_eventuallyLE (h₁.1.sup h₂.1) (.of_forall fun _ ↦ le_max_left ..) hw₁.symm
  · exact h₂.of_eventuallyLE (h₁.1.sup h₂.1) (.of_forall fun _ ↦ le_max_right ..) hw₂.symm

theorem PlurisubharmonicAt.add_mul_log_norm (h : PlurisubharmonicAt w z) (a : ℝ) {f : E → ℂ}
    (hf : AnalyticAt ℂ f z) (ne : f z ≠ 0) :
    PlurisubharmonicAt (fun x ↦ w x + (a * log ‖f x‖ : ℝ)) z := by
  have continuous : ContinuousAt (log ‖f ·‖) z := hf.continuousAt.norm.log (by simpa)
  refine ⟨h.1.add_coe (continuous.const_mul a), EReal.add_ne_top h.2 (EReal.coe_ne_top _), ?_⟩
  rintro γ hγ rfl
  have harmonic : HarmonicAt (a * log ‖f <| γ ·‖) 0 :=
    ((hf.comp hγ).harmonicAt_log_norm ne).const_smul
  simpa using! (h.laplacianGE γ hγ rfl).add (q := 0) harmonic continuousAt_const

theorem PlurisubharmonicAt.add_log_enorm (h : PlurisubharmonicAt w z) {f : E → F}
    (hf : AnalyticAt ℂ f z) : PlurisubharmonicAt (fun y ↦ w y + ENNReal.log ‖f y‖ₑ) z := by
  have usc := h.upperSemicontinuousAt.add_of_ne_top
    (ENNReal.continuous_log.continuousAt.comp hf.continuousAt.enorm).upperSemicontinuousAt h.ne_top
    (by simp)
  by_cases hz : f z = 0
  · exact ⟨usc, by simp [hz], fun γ _ centre ↦ .of_eq_bot (by simp [centre, hz])⟩
  obtain ⟨l, norm_l, hl⟩ := exists_dual_vector ℂ (f z) (norm_ne_zero_iff.2 hz)
  have hlf : AnalyticAt ℂ (fun y ↦ l (f y)) z := (l.analyticAt _).comp hf
  have hlz : l (f z) ≠ 0 := by simpa [hl] using hz
  refine (h.add_mul_log_norm 1 hlf hlz).of_eventuallyLE usc ?_ ?_
  · filter_upwards [hlf.continuousAt.eventually_ne hlz] with y hy
    have le : ‖l (f y)‖ₑ ≤ ‖f y‖ₑ := by simpa [enorm_le_iff_norm_le, norm_l] using l.le_opNorm (f y)
    grw [one_mul, ← ENNReal.log_enorm_of_ne_zero hy, le]
  · simp [ENNReal.log_enorm_of_ne_zero hz, hl]

theorem plurisubharmonicAt_log_enorm {f : E → F} (hf : AnalyticAt ℂ f z) :
    PlurisubharmonicAt (fun y ↦ ENNReal.log ‖f y‖ₑ) z := by
  simpa using (plurisubharmonicAt_const EReal.zero_ne_top).add_log_enorm hf

theorem PlurisubharmonicOn.mono (h : PlurisubharmonicOn w U) (hV : V ⊆ U) :
    PlurisubharmonicOn w V :=
  fun z hz ↦ h z (hV hz)

end SeveralVariables
