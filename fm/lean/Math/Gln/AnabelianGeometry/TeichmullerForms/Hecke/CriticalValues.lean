import Gln.AnabelianGeometry.TeichmullerForms.Hecke.ZeroSums

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.Extremal
open Filter Topology Metric Complex Asymptotics
open scoped ComplexConjugate

def rho (s : ℂ) : ℝ := 1 - ‖s‖ ^ 2

theorem ofReal_rho (s : ℂ) : (rho s : ℂ) = 1 - conj s * s := by simp [rho, conj_mul']

theorem rho_pos {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1) : 0 < rho s := by simpa [rho] using hs

@[fun_prop]
theorem continuous_rho : Continuous rho := by unfold rho; fun_prop

theorem weight_expansion {a s w : ℂ} (hw : w = 1 - conj a * s) (h : w ≠ 0) :
    rho a ^ 3 * rho s / ‖w‖ ^ 4 = 1 + 2 * (conj a * (s - a) / w).re +
      ‖s - a‖ ^ 2 * ((‖a‖ ^ 2 - rho a ^ 2 / ‖w‖ ^ 2) / ‖w‖ ^ 2) := by
  have h' : conj w ≠ 0 := by simpa
  rw [show ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 by ring]
  apply ofReal_injective
  push_cast
  simp only [← conj_mul', re_eq_add_conj, ofReal_rho, map_div₀]
  field_simp
  simp only [hw, map_sub, map_mul, map_one, conj_conj]
  ring

theorem four_mul_re_le (z : ℂ) : 4 * z.re - 3 ≤ ‖z‖ ^ 4 := by
  nlinarith [re_le_norm z, sq_nonneg (‖z‖ - 1), sq_nonneg (‖z‖ ^ 2 - 1)]

theorem frequently_critical_and_lt {r r' H : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (hr : AnalyticAt ℂ r x)
    (hr' : AnalyticAt ℂ r' x) (hx : x.1 ∈ ball (0 : ℂ) 1) (hcrit : derivSnd r x = 0)
    (hiso : ∀ᶠ u in 𝓝[≠] x.2, derivSnd r (x.1, u) ≠ 0)
    (hH : ∀ y, H y = rho y.1 * derivFst r y - conj (r' y) + conj y.1 * r y) (h0 : H x ≠ 0) :
    ∃ᶠ y in 𝓝 x, derivSnd r y = 0 ∧ ‖H x‖ ^ 4 / rho x.1 < ‖H y‖ ^ 4 / rho y.1 := by
  have hρ := rho_pos hx
  have hρ' : (rho x.1 : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hA := analyticAt_derivFst hr
  have hfst : AnalyticAt ℂ (fun y : ℂ × ℂ => y.1) x := analyticAt_fst
  obtain ⟨w, hw⟩ : ∃ w : ℂ × ℂ → ℂ, ∀ y, w y = 1 - conj x.1 * y.1 := ⟨_, fun _ => rfl⟩
  have hwa : AnalyticAt ℂ w x := by rw [funext hw]; fun_prop
  have hwc := hwa.continuousAt
  have hwx : w x = rho x.1 := by rw [hw, ofReal_rho]
  have hw0 : w x ≠ 0 := hwx ▸ hρ'
  obtain ⟨c, hc⟩ : ∃ c, c = rho x.1 / H x := ⟨_, rfl⟩
  let E (y : ℂ × ℂ) := r y - r x - derivFst r y * (y.1 - x.1)
  let F (y : ℂ × ℂ) := c * (derivFst r y + conj x.1 / rho x.1 * E y)
  let F' (y : ℂ × ℂ) := conj c * (y.1 * conj (r x) - r' y) / w y
  let err (y : ℂ × ℂ) := c / rho x.1 / conj (w y) * E y * conj (y.1 - x.1)
  let G (y : ℂ × ℂ) := 4 * (F y + F' y) - 2 * (conj x.1 * (y.1 - x.1) / w y)
  have hG : AnalyticAt ℂ G x := by
    simp only [G, F, F', E]
    fun_prop (disch := assumption)
  have hre (y) (hy : w y ≠ 0) : (G y).re =
      4 * (c * H y / conj (w y)).re - 4 * (err y).re - 2 * (conj x.1 * (y.1 - x.1) / w y).re := by
    have hy' : conj (w y) ≠ 0 := by simpa
    have : c * H y / conj (w y) = F y + conj (F' y) + err y := by
      simp only [F, F', err, E, hH, map_div₀]
      field_simp
      simp only [hw, ofReal_rho, map_sub, map_mul, map_one, conj_conj]
      ring
    simp [this, G]
    ring
  have hGx : (G x).re = 4 := by simp [hre x hw0, err, hc, h0, hwx, hρ.ne']
  have hE : E =o[𝓝[{y | derivSnd r y = 0}] x] fun y => y.1 - x.1 := by
    have := ((isLittleO_one_iff ℂ).2 (tendsto_sub_nhds_zero_iff.2 hA.continuousAt)).mul_isBigO
      (isBigO_refl (fun y : ℂ × ℂ => y.1 - x.1) _)
    simp only [one_mul] at this
    exact ((isLittleO_criticalValue hr).sub (this.mono nhdsWithin_le_nhds)).congr_left fun y => by
      simp only [E]; ring
  have hcoef : ContinuousAt (fun y => c / rho x.1 / conj (w y)) x := by fun_prop (disch := simpa)
  have herr := eventually_nhdsWithin_iff.1
    ((((hcoef.tendsto.isBigO_one ℂ).mono nhdsWithin_le_nhds).mul_isLittleO hE).def
      (show (0 : ℝ) < 1 / 16 by norm_num))
  have hκ : ∀ᶠ y in 𝓝 x, (‖x.1‖ ^ 2 - rho x.1 ^ 2 / ‖w y‖ ^ 2) / ‖w y‖ ^ 2 < -1 / 2 := by
    refine ContinuousAt.eventually_lt (by fun_prop (disch := simpa)) continuousAt_const ?_
    rw [hwx, Complex.norm_of_nonneg hρ.le, div_self (by positivity), div_lt_iff₀ (by positivity)]
    nlinarith [show rho x.1 = 1 - ‖x.1‖ ^ 2 from rfl, sq_nonneg ‖x.1‖]
  refine (frequently_zero_and_lt_re (analyticAt_derivSnd hr) hG hcrit hiso
    (show (0 : ℝ) < 1 / 4 by norm_num)).mp ?_
  filter_upwards [herr, hκ, hwc.eventually_ne hw0, continuousAt_fst.eventually_mem (isOpen_ball.mem_nhds hx)]
    with y herr hκ hwy hy ⟨hcy, hlt⟩
  refine ⟨hcy, lt_of_not_ge fun hle => ?_⟩
  have h1 : ‖err y‖ ≤ 1 / 16 * ‖y.1 - x.1‖ * ‖y.1 - x.1‖ := by
    rw [norm_mul, norm_conj]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_mul] using herr hcy) (norm_nonneg _)
  have h2 : ‖c * H y / conj (w y)‖ ^ 4 ≤ rho x.1 ^ 3 * rho y.1 / ‖w y‖ ^ 4 := by
    rw [norm_div, norm_conj, div_pow, norm_mul, mul_pow, hc, norm_div, Complex.norm_of_nonneg hρ.le]
    grw [(div_le_iff₀ (rho_pos hy)).1 hle]
    apply le_of_eq
    field_simp
  rw [weight_expansion (hw y) hwy] at h2
  rw [hGx, hre y hwy] at hlt
  linarith [four_mul_re_le (c * H y / conj (w y)), (abs_le.1 (abs_re_le_norm (err y))).1,
    mul_le_mul_of_nonneg_left hκ.le (sq_nonneg ‖y.1 - x.1‖)]

theorem eventually_exists_zero {f : ℂ × ℂ → ℂ} {s u : ℂ} (hf : AnalyticAt ℂ f (s, u)) (h0 : f (s, u) = 0)
    (hiso : ∀ᶠ v in 𝓝[≠] u, f (s, v) ≠ 0) {V : Set (ℂ × ℂ)} (hV : V ∈ 𝓝 (s, u)) :
    ∀ᶠ t in 𝓝 s, ∃ v, (t, v) ∈ V ∧ f (t, v) = 0 := by
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (inter_mem hV hf.eventually_analyticAt)
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hB (eventually_nhdsWithin_iff.1 hiso))
  have hmem {t v} (ht : t ∈ A) (hv : v ∈ closedBall u r) : (t, v) ∈ V ∧ AnalyticAt ℂ f (t, v) :=
    hAB ⟨ht, (hsub hv).1⟩
  filter_upwards [hA, (isCompact_sphere u r).eventually_forall_of_forall_eventually (x₀ := s)
    (P := fun t v => ‖f (t, u)‖ < ‖f (t, v)‖) fun v hv =>
      ContinuousAt.eventually_lt hf.curry_left.continuousAt.fst'.norm
        (hmem (mem_of_mem_nhds hA) (sphere_subset_closedBall hv)).2.continuousAt.norm
        (by simpa [h0] using (hsub (sphere_subset_closedBall hv)).2 (ne_of_mem_sphere hv hr.ne'))] with t ht hlt
  by_contra! hne
  obtain ⟨v, hv, hmax⟩ := exists_mem_frontier_isMaxOn_norm isBounded_ball (nonempty_ball.2 hr)
    (DifferentiableOn.diffContOnCl_ball (𝕜 := ℂ) (f := fun v => (f (t, v))⁻¹) (c := u)
      (fun v hv => ((hmem ht hv).2.curry_right.inv (hne v (hmem ht hv).1)).differentiableWithinAt) subset_rfl)
  exact (inv_strictAnti₀ (norm_pos_iff.2 (hne u (hmem ht (mem_closedBall_self hr.le)).1))
    (hlt v (frontier_ball_subset_sphere hv))).not_ge (by simpa using hmax (subset_closure (mem_ball_self hr)))

theorem exists_frequently_fst_ne {κ Y : Type} [Countable κ] [TopologicalSpace Y] [SecondCountableTopology Y]
    (Q : κ → ℂ × Y → Prop) {s : ℂ} (h : ∀ᶠ t in 𝓝 s, ∃ k y, Q k (t, y)) :
    ∃ k w, Q k w ∧ ∃ᶠ w' in 𝓝 w, Q k w' ∧ w'.1 ≠ w.1 := by
  by_contra! hne
  choose S _ hS hcov using fun k => TopologicalSpace.countable_cover_nhdsWithin (s := {w | Q k w})
    (f := fun w : ℂ × Y => {w' : ℂ × Y | w'.1 = w.1}) fun w hw => eventually_nhdsWithin_iff.2 (hne k w hw)
  obtain ⟨t, ht, k, y, hy⟩ :=
    ((Set.countable_iUnion fun k => (hS k).image Prod.fst).dense_compl ℂ).inter_nhds_nonempty h
  obtain ⟨w, hw, e⟩ := Set.mem_iUnion₂.1 (hcov k hy)
  exact ht (Set.mem_iUnion.2 ⟨k, w, hw, Eq.symm e⟩)

theorem derivFst_eq_add {r k : ℂ × ℂ → ℂ} {s u v a b : ℂ} (hr : AnalyticAt ℂ r (s, u))
    (hk : AnalyticAt ℂ k (s, v)) (h0 : r (s, u) = k (s, v) + (a + s * b))
    (h : ∃ᶠ w : ℂ × ℂ × ℂ in 𝓝 (s, u, v), w.1 ≠ s ∧ derivSnd r (w.1, w.2.1) = 0 ∧ derivSnd k (w.1, w.2.2) = 0 ∧
      r (w.1, w.2.1) = k (w.1, w.2.2) + (a + w.1 * b)) : derivFst r (s, u) = derivFst k (s, v) + b := by
  obtain ⟨w, hw, h⟩ := exists_seq_forall_of_frequently h
  have e := ((isLittleO_criticalValue hr).comp_tendsto (tendsto_nhdsWithin_iff.2
    ⟨hw.fst_nhds.prodMk_nhds hw.snd_nhds.fst_nhds, .of_forall fun n => (h n).2.1⟩)).tendsto_div_nhds_zero
  have e' := ((isLittleO_criticalValue hk).comp_tendsto (tendsto_nhdsWithin_iff.2
    ⟨hw.fst_nhds.prodMk_nhds hw.snd_nhds.snd_nhds, .of_forall fun n => (h n).2.2.1⟩)).tendsto_div_nhds_zero
  have : (0 - 0 : ℂ) = derivFst k (s, v) + b - derivFst r (s, u) := by
    refine tendsto_nhds_unique_of_eventuallyEq (e.sub e') tendsto_const_nhds (.of_forall fun n => ?_)
    have := sub_ne_zero.2 (h n).1
    simp only [Function.comp_def, h0, (h n).2.2.2]
    field_simp
    ring
  linear_combination this

theorem mul_conj_deriv_eq {k z₁ z₂ A : ℂ → ℂ} {u : ℂ} (hk : AnalyticAt ℂ k u) (h₁ : AnalyticAt ℂ z₁ u)
    (h₂ : AnalyticAt ℂ z₂ u) (hA : AnalyticAt ℂ A u)
    (h : ∀ᶠ v in 𝓝 u, k v * conj (z₁ v) - conj (z₂ v) = A v) :
    k u * conj (deriv z₁ u) = conj (deriv z₂ u) := by
  have D {f : ℂ → ℂ} (hf : AnalyticAt ℂ f u) := hf.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have e := (((D hk).fun_mul (D h₁).star).fun_sub (D h₂).star).unique ((D hA).congr_of_eventuallyEq h)
  have e₁ := congrArg (· 1) e
  have e₂ := congrArg (· Complex.I) e
  simp at e₁ e₂
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination (Complex.I * e₁ - e₂) / 2

theorem exists_real_ratio {z₁ z₂ A₁ A₂ : ℂ → ℂ} {u : ℂ} (h₁ : AnalyticAt ℂ z₁ u) (h₂ : AnalyticAt ℂ z₂ u)
    (hA₁ : AnalyticAt ℂ A₁ u) (hA₂ : AnalyticAt ℂ A₂ u) (hu : deriv z₁ u ≠ 0)
    (h : ∀ᶠ v in 𝓝 u, deriv z₂ v * (A₁ v - conj (z₁ v)) = deriv z₁ v * (A₂ v - conj (z₂ v))) :
    ∃ t : ℝ, ∀ᶠ v in 𝓝 u, deriv z₂ v = t * deriv z₁ v := by
  let k (v : ℂ) := deriv z₂ v / deriv z₁ v
  have hk : AnalyticAt ℂ k u := h₂.deriv.div h₁.deriv hu
  have hne := h₁.deriv.continuousAt.eventually_ne hu
  have e : ∀ᶠ v in 𝓝 u, k v * conj (z₁ v) - conj (z₂ v) = k v * A₁ v - A₂ v := by
    filter_upwards [h, hne] with v hv hne
    simp only [k]
    field_simp
    linear_combination -hv
  have hreal : ∀ᶠ v in 𝓝 u, AnalyticAt ℂ k v ∧ (k v).im = 0 := by
    filter_upwards [hk.eventually_analyticAt, h₁.eventually_analyticAt, h₂.eventually_analyticAt,
      ((hk.mul hA₁).sub hA₂).eventually_analyticAt, e.eventually_nhds, hne] with v hk h₁ h₂ hA e hne
    exact ⟨hk, Complex.conj_eq_iff_im.1 ((map_div₀ _ _ _).trans
      (div_eq_of_eq_mul (by simpa) (mul_conj_deriv_eq hk h₁ h₂ hA e).symm))⟩
  obtain ⟨ε, hε, hball⟩ := eventually_nhds_iff_ball.1 hreal
  obtain ⟨c, hc⟩ := AnalyticOnNhd.eq_const_of_im_eq_const (fun v hv => (hball v hv).1)
    (fun v hv => (hball v hv).2) isOpen_ball (isConnected_ball hε)
  refine ⟨c.re, ?_⟩
  filter_upwards [ball_mem_nhds u hε, hne] with v hv hne
  exact (div_eq_iff hne).1 (Complex.ext (congrArg Complex.re (hc v hv) :) (hball v hv).2)

end MainClauses.AnabelianReciprocity.Forms.Hecke.Extremal
