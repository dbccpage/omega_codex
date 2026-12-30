import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Osgood.CauchySecondOrder
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Osgood.TaylorSeries

noncomputable section
namespace AbcNumberFields.Torelli
open Set Filter Metric
open scoped Topology ContDiff

namespace OsgoodLemma

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [FiniteDimensional ℂ E] [CompleteSpace F] in
private theorem differentiableAt_line {f : E → F} {U : Set E}
    (h : ∀ x ∈ U, ∀ v, DifferentiableAt ℂ (fun t : ℂ => f (x + t • v)) 0)
    {y v : E} {t : ℂ} (hy : y + t • v ∈ U) :
    DifferentiableAt ℂ (fun s : ℂ => f (y + s • v)) t := by
  have h1 := h _ hy v
  have e : (fun s : ℂ => f (y + s • v)) =
      (fun s : ℂ => f (y + t • v + s • v)) ∘ (fun s => s - t) := by
    ext s; simp only [Function.comp_apply, sub_smul]; congr 1; abel
  rw [e]
  refine DifferentiableAt.comp t ?_ (differentiableAt_id.sub_const t)
  simpa using h1

omit [NormedSpace ℂ F] [CompleteSpace F] in
private theorem exists_ball_bound {f : E → F} {U : Set E} (hU : IsOpen U) (hc : ContinuousOn f U)
    {x : E} (hx : x ∈ U) :
    ∃ r > 0, ∃ M, closedBall x (2 * r) ⊆ U ∧ ∀ z ∈ closedBall x (2 * r), ‖f z‖ ≤ M := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  have hsub : closedBall x (2 * (ε / 4)) ⊆ U :=
    (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall x (2 * (ε / 4))).exists_bound_of_continuousOn (hc.mono hsub)
  exact ⟨ε / 4, by positivity, M, hsub, hM⟩

omit [FiniteDimensional ℂ E] in
private theorem norm_sub_sub_lineDeriv_le {f : E → F} {U : Set E}
    (h : ∀ x ∈ U, ∀ v, DifferentiableAt ℂ (fun t : ℂ => f (x + t • v)) 0)
    {x : E} {r M : ℝ} (hsub : closedBall x (2 * r) ⊆ U)
    (hM : ∀ z ∈ closedBall x (2 * r), ‖f z‖ ≤ M)
    {y v : E} (hy : y ∈ closedBall x r) {R : ℝ} (hR : 0 < R) (hRv : R * ‖v‖ ≤ r) {t : ℂ}
    (ht : ‖t‖ ≤ R / 2) :
    ‖f (y + t • v) - f y - t • lineDeriv ℂ f y v‖ ≤ 4 * M * ‖t‖ ^ 2 / R ^ 2 := by
  have hmem : ∀ s : ℂ, ‖s‖ ≤ R → y + s • v ∈ closedBall x (2 * r) := by
    intro s hs
    rw [mem_closedBall] at hy ⊢
    rw [dist_eq_norm] at hy ⊢
    calc ‖y + s • v - x‖ = ‖(y - x) + s • v‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖s • v‖ := norm_add_le _ _
      _ ≤ r + R * ‖v‖ := by rw [norm_smul]; gcongr
      _ ≤ 2 * r := by linarith
  have key := CauchySecondOrder.norm_sub_sub_smul_deriv_le (g := fun s : ℂ => f (y + s • v)) hR
    (fun s hs => (differentiableAt_line h
      (hsub (hmem s (mem_closedBall_zero_iff.1 hs)))).differentiableWithinAt)
    (fun s hs => hM _ (hmem s (mem_sphere_zero_iff_norm.1 hs).le)) ht
  simpa [lineDeriv] using key

omit [FiniteDimensional ℂ E] in
private theorem dist_lineDeriv_le {f : E → F} {U : Set E}
    (h : ∀ x ∈ U, ∀ v, DifferentiableAt ℂ (fun t : ℂ => f (x + t • v)) 0)
    {x : E} {r M : ℝ} (hsub : closedBall x (2 * r) ⊆ U)
    (hM : ∀ z ∈ closedBall x (2 * r), ‖f z‖ ≤ M)
    {y w : E} (hy : y ∈ closedBall x r) {R : ℝ} (hR : 0 < R) (hRw : R * ‖w‖ ≤ r) {τ : ℂ}
    (hτ0 : τ ≠ 0) (hτ : ‖τ‖ ≤ R / 2) :
    dist (lineDeriv ℂ f y w) (τ⁻¹ • (f (y + τ • w) - f y)) ≤ 4 * M * ‖τ‖ / R ^ 2 := by
  have hest := norm_sub_sub_lineDeriv_le h hsub hM hy hR hRw hτ
  have e : lineDeriv ℂ f y w - τ⁻¹ • (f (y + τ • w) - f y) =
      -(τ⁻¹ • (f (y + τ • w) - f y - τ • lineDeriv ℂ f y w)) := by
    rw [smul_sub (τ⁻¹) _ (τ • _), smul_smul, inv_mul_cancel₀ hτ0, one_smul]; abel
  have hn : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  rw [dist_eq_norm, e, norm_neg, norm_smul, norm_inv]
  calc ‖τ‖⁻¹ * ‖f (y + τ • w) - f y - τ • lineDeriv ℂ f y w‖
      ≤ ‖τ‖⁻¹ * (4 * M * ‖τ‖ ^ 2 / R ^ 2) := by gcongr
    _ = 4 * M * ‖τ‖ / R ^ 2 := by field_simp

private theorem tendstoUniformlyOn_lineDeriv {α : Type} {f : E → F} {U : Set E}
    (h : ∀ x ∈ U, ∀ v, DifferentiableAt ℂ (fun t : ℂ => f (x + t • v)) 0)
    {x : E} {r M : ℝ} (hr : 0 < r) (hsub : closedBall x (2 * r) ⊆ U)
    (hM : ∀ z ∈ closedBall x (2 * r), ‖f z‖ ≤ M) (w : E) {Y : α → E} {S : Set α}
    (hY : ∀ a ∈ S, Y a ∈ closedBall x r) :
    TendstoUniformlyOn (fun (τ : ℂ) a => τ⁻¹ • (f (Y a + τ • w) - f (Y a)))
      (fun a => lineDeriv ℂ f (Y a) w) (𝓝[≠] 0) S := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM x (mem_closedBall_self (by linarith)))
  set R := r / (‖w‖ + 1) with hRdef
  have hR : 0 < R := by positivity
  have hRw : R * ‖w‖ ≤ r := by
    rw [hRdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg w]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hδ : 0 < min (R / 2) (ε * R ^ 2 / (4 * M + 1)) := by positivity
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hδ), self_mem_nhdsWithin]
    with τ hτ hτ0
  intro a ha
  have hτb : ‖τ‖ < min (R / 2) (ε * R ^ 2 / (4 * M + 1)) := by simpa using hτ
  have h1 := dist_lineDeriv_le h hsub hM (hY a ha) hR hRw hτ0
    (le_of_lt (lt_of_lt_of_le hτb (min_le_left _ _)))
  have h2 : ‖τ‖ * (4 * M + 1) < ε * R ^ 2 :=
    (lt_div_iff₀ (by positivity)).1 (lt_of_lt_of_le hτb (min_le_right _ _))
  refine lt_of_le_of_lt h1 ?_
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg τ]

private theorem continuousAt_lineDeriv {f : E → F} {U : Set E} (hU : IsOpen U)
    (hc : ContinuousOn f U) (h : ∀ x ∈ U, ∀ v, DifferentiableAt ℂ (fun t : ℂ => f (x + t • v)) 0)
    {x : E} (hx : x ∈ U) (w : E) : ContinuousAt (fun y => lineDeriv ℂ f y w) x := by
  obtain ⟨r, hr, M, hsub, hM⟩ := exists_ball_bound hU hc hx
  have hunif := tendstoUniformlyOn_lineDeriv h hr hsub hM w (Y := id) (S := ball x r)
    (fun a ha => ball_subset_closedBall ha)
  have hcont : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ContinuousOn
      (fun a => τ⁻¹ • (f (id a + τ • w) - f (id a))) (ball x r) := by
    have hδ : 0 < r / (‖w‖ + 1) := by positivity
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hδ)] with τ hτ
    have hτ' : ‖τ‖ * ‖w‖ ≤ r := by
      have : ‖τ‖ < r / (‖w‖ + 1) := by simpa using hτ
      rw [lt_div_iff₀ (by positivity)] at this; nlinarith [norm_nonneg w, norm_nonneg τ]
    have hmap : MapsTo (fun a => a + τ • w) (ball x r) U := by
      intro a ha
      apply hsub
      rw [mem_closedBall, dist_eq_norm]
      rw [mem_ball, dist_eq_norm] at ha
      calc ‖a + τ • w - x‖ = ‖(a - x) + τ • w‖ := by congr 1; abel
        _ ≤ ‖a - x‖ + ‖τ • w‖ := norm_add_le _ _
        _ ≤ r + r := by rw [norm_smul]; gcongr
        _ = 2 * r := by ring
    have hU' : MapsTo id (ball x r) U := fun a ha =>
      hsub (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall ha))
    exact continuousOn_const.smul ((hc.comp (continuousOn_id.add continuousOn_const) hmap).sub
      (hc.comp continuousOn_id hU'))
  exact (hunif.continuousOn hcont.frequently).continuousAt (ball_mem_nhds x hr)

private theorem lineDeriv_add_of_lines {f : E → F} {U : Set E} (hU : IsOpen U)
    (hc : ContinuousOn f U) (h : ∀ x ∈ U, ∀ v, DifferentiableAt ℂ (fun t : ℂ => f (x + t • v)) 0)
    {x : E} (hx : x ∈ U) (v w : E) :
    lineDeriv ℂ f x (v + w) = lineDeriv ℂ f x v + lineDeriv ℂ f x w := by
  obtain ⟨r, hr, M, hsub, hM⟩ := exists_ball_bound hU hc hx
  set R := r / (‖v‖ + ‖w‖ + 1) with hRdef
  have hR : 0 < R := by positivity
  have hK : R * (‖v‖ + ‖w‖) ≤ r := by
    rw [hRdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg v, norm_nonneg w]
  have hRv : R * ‖v‖ ≤ r := by nlinarith [norm_nonneg w]
  have hRw : R * ‖w‖ ≤ r := by nlinarith [norm_nonneg v]
  have hRvw : R * ‖v + w‖ ≤ r := le_trans (by gcongr; exact norm_add_le _ _) hK
  have hx0 : x ∈ closedBall x r := mem_closedBall_self hr.le
  set G : ℂ → F := fun t => lineDeriv ℂ f x (v + w) - lineDeriv ℂ f x v -
    lineDeriv ℂ f (x + t • v) w with hG
  have h1 : Tendsto G (𝓝[≠] 0) (𝓝 (lineDeriv ℂ f x (v + w) - lineDeriv ℂ f x v -
      lineDeriv ℂ f x w)) := by
    have hca := continuousAt_lineDeriv hU hc h hx w
    have hlin : ContinuousAt (fun t : ℂ => x + t • v) 0 := by fun_prop
    have h3 : ContinuousAt (fun t : ℂ => lineDeriv ℂ f (x + t • v) w) 0 :=
      ContinuousAt.comp_of_eq hca hlin (by simp)
    have h4 := (continuousAt_const (y := lineDeriv ℂ f x (v + w) - lineDeriv ℂ f x v)).sub h3
    have h5 := h4.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    convert h5 using 2; simp
  have h2 : Tendsto G (𝓝[≠] 0) (𝓝 0) := by
    have hlim : Tendsto (fun t : ℂ => 12 * M / R ^ 2 * ‖t‖) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℂ => 12 * M / R ^ 2 * ‖t‖) (𝓝 0) (𝓝 (12 * M / R ^ 2 * ‖(0 : ℂ)‖)) :=
        (continuous_const.mul continuous_norm).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    have hδ : 0 < R / 2 := by positivity
    filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) hδ),
      self_mem_nhdsWithin] with t ht ht0
    have ht' : ‖t‖ ≤ R / 2 := by simpa using ht
    have ht0' : t ≠ 0 := ht0
    have htn : 0 < ‖t‖ := norm_pos_iff.2 ht0'
    have hyt : x + t • v ∈ closedBall x r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
      nlinarith [norm_nonneg v]
    have a1 := norm_sub_sub_lineDeriv_le h hsub hM hx0 hR hRvw ht'
    have a2 := norm_sub_sub_lineDeriv_le h hsub hM hx0 hR hRv ht'
    have a3 := norm_sub_sub_lineDeriv_le h hsub hM hyt hR hRw ht'
    have e : t • G t = -((f (x + t • (v + w)) - f x - t • lineDeriv ℂ f x (v + w)) -
        (f (x + t • v) - f x - t • lineDeriv ℂ f x v) -
        (f (x + t • v + t • w) - f (x + t • v) - t • lineDeriv ℂ f (x + t • v) w)) := by
      rw [hG]; simp only [smul_sub]
      rw [show x + t • (v + w) = x + t • v + t • w by rw [smul_add, add_assoc]]; abel
    have hb : ‖t‖ * ‖G t‖ ≤ 12 * M / R ^ 2 * ‖t‖ * ‖t‖ := by
      rw [← norm_smul, e, norm_neg]
      calc _ ≤ ‖f (x + t • (v + w)) - f x - t • lineDeriv ℂ f x (v + w)‖ +
            ‖f (x + t • v) - f x - t • lineDeriv ℂ f x v‖ +
            ‖f (x + t • v + t • w) - f (x + t • v) - t • lineDeriv ℂ f (x + t • v) w‖ :=
            norm_sub_le_of_le (norm_sub_le _ _) le_rfl
        _ ≤ 4 * M * ‖t‖ ^ 2 / R ^ 2 + 4 * M * ‖t‖ ^ 2 / R ^ 2 + 4 * M * ‖t‖ ^ 2 / R ^ 2 := by
            gcongr
        _ = 12 * M / R ^ 2 * ‖t‖ * ‖t‖ := by ring
    exact le_of_mul_le_mul_left (by linarith) htn
  have := tendsto_nhds_unique h1 h2
  rw [sub_sub, sub_eq_zero] at this
  exact this

private theorem hasFDerivAt_of_lines {f : E → F} {U : Set E} (hU : IsOpen U)
    (hc : ContinuousOn f U) (h : ∀ x ∈ U, ∀ v, DifferentiableAt ℂ (fun t : ℂ => f (x + t • v)) 0)
    {x : E} (hx : x ∈ U) :
    ∃ L : E →L[ℂ] F, HasFDerivAt f L x ∧ ∀ v, L v = lineDeriv ℂ f x v := by
  let L0 : E →ₗ[ℂ] F :=
    { toFun := lineDeriv ℂ f x
      map_add' := lineDeriv_add_of_lines hU hc h hx
      map_smul' := fun c v => lineDeriv_smul }
  refine ⟨LinearMap.toContinuousLinearMap L0, ?_, fun v => rfl⟩
  obtain ⟨r, hr, M, hsub, hM⟩ := exists_ball_bound hU hc hx
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun k : E => ‖k‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound (4 * M / (r / 2) ^ 2) ?_
  filter_upwards [ball_mem_nhds (0 : E) (by positivity : (0 : ℝ) < r / 4)] with k hk
  have hk' : ‖k‖ < r / 4 := by simpa using hk
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hkn : 0 < ‖k‖ := norm_pos_iff.2 hk0
  set t : ℂ := (‖k‖ : ℂ) with ht
  have htn : ‖t‖ = ‖k‖ := by simp [ht]
  have ht0 : t ≠ 0 := by rw [← norm_pos_iff, htn]; exact hkn
  set u : E := t⁻¹ • k with hu
  have hku : t • u = k := by rw [hu, smul_smul, mul_inv_cancel₀ ht0, one_smul]
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, htn, inv_mul_cancel₀ hkn.ne']
  have hest := norm_sub_sub_lineDeriv_le h hsub hM (mem_closedBall_self hr.le) (R := r / 2)
    (by positivity) (by rw [hun]; linarith) (t := t) (by rw [htn]; linarith)
  have hL : LinearMap.toContinuousLinearMap L0 k = t • lineDeriv ℂ f x u := by
    rw [← hku]; exact lineDeriv_smul
  rw [hL]
  conv_lhs => rw [← hku]
  refine le_trans hest (le_of_eq ?_)
  rw [htn, Real.norm_of_nonneg (by positivity)]
  ring

private theorem differentiableAt_lineDeriv_line {f : E → F} {U : Set E} (hU : IsOpen U)
    (hc : ContinuousOn f U) (h : ∀ x ∈ U, ∀ v, DifferentiableAt ℂ (fun t : ℂ => f (x + t • v)) 0)
    {x : E} (hx : x ∈ U) (v w : E) :
    DifferentiableAt ℂ (fun t : ℂ => lineDeriv ℂ f (x + t • v) w) 0 := by
  obtain ⟨r, hr, M, hsub, hM⟩ := exists_ball_bound hU hc hx
  set R := r / (‖v‖ + ‖w‖ + 1) with hRdef
  have hR : 0 < R := by positivity
  have hK : R * (‖v‖ + ‖w‖) ≤ r := by
    rw [hRdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg v, norm_nonneg w]
  have hY : ∀ t ∈ ball (0 : ℂ) R, x + t • v ∈ closedBall x r := by
    intro t ht
    have ht' : ‖t‖ < R := by simpa using ht
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg v, norm_nonneg w]
  have hunif := tendstoUniformlyOn_lineDeriv h hr hsub hM w (Y := fun t : ℂ => x + t • v) hY
  have hdiff : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), DifferentiableOn ℂ
      (fun t : ℂ => τ⁻¹ • (f (x + t • v + τ • w) - f (x + t • v))) (ball 0 R) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hR)] with τ hτ
    have hτ' : ‖τ‖ < R := by simpa using hτ
    intro t ht
    have ht' : ‖t‖ < R := by simpa using ht
    have hin : x + τ • w + t • v ∈ U := by
      apply hsub
      rw [mem_closedBall, dist_eq_norm]
      calc ‖x + τ • w + t • v - x‖ = ‖τ • w + t • v‖ := by congr 1; abel
        _ ≤ ‖τ • w‖ + ‖t • v‖ := norm_add_le _ _
        _ ≤ R * ‖w‖ + R * ‖v‖ := by rw [norm_smul, norm_smul]; gcongr
        _ ≤ 2 * r := by nlinarith [norm_nonneg v, norm_nonneg w]
    have hin2 : x + t • v ∈ U := hsub (closedBall_subset_closedBall (by linarith) (hY t ht))
    have d1 : DifferentiableAt ℂ (fun s : ℂ => f (x + s • v + τ • w)) t := by
      have := differentiableAt_line h hin
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only; congr 1; abel
    have d2 : DifferentiableAt ℂ (fun s : ℂ => f (x + s • v)) t := differentiableAt_line h hin2
    exact ((d1.sub d2).const_smul τ⁻¹).differentiableWithinAt
  have := hunif.tendstoLocallyUniformlyOn.differentiableOn hdiff isOpen_ball
  exact this.differentiableAt (ball_mem_nhds 0 hR)

omit [CompleteSpace F] in
private theorem clm_eq_sum_basis (L : E →L[ℂ] F) :
    L = ∑ i, ContinuousLinearMap.smulRightL ℂ E F
      (LinearMap.toContinuousLinearMap ((Module.finBasis ℂ E).coord i))
      (L (Module.finBasis ℂ E i)) := by
  ext u
  set b := Module.finBasis ℂ E
  conv_lhs => rw [← b.sum_repr u]
  rw [map_sum]
  simp [b]

private theorem differentiableOn_of_lines {f : E → F} {U : Set E} (hU : IsOpen U) (hc : ContinuousOn f U)
    (h : ∀ x ∈ U, ∀ v, DifferentiableAt ℂ (fun t : ℂ => f (x + t • v)) 0) :
    DifferentiableOn ℂ f U ∧ ContinuousOn (fderiv ℂ f) U ∧
      ∀ x ∈ U, ∀ v, DifferentiableAt ℂ (fun t : ℂ => fderiv ℂ f (x + t • v)) 0 := by
  have hfd : ∀ x ∈ U, ∀ w, fderiv ℂ f x w = lineDeriv ℂ f x w := by
    intro x hx w
    obtain ⟨L, hL, hLv⟩ := hasFDerivAt_of_lines hU hc h hx
    rw [hL.fderiv, hLv]
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨L, hL, -⟩ := hasFDerivAt_of_lines hU hc h hx
    exact hL.differentiableAt.differentiableWithinAt
  · rw [continuousOn_clm_apply]
    intro w x hx
    have hca := continuousAt_lineDeriv hU hc h hx w
    have hev : (fun y => lineDeriv ℂ f y w) =ᶠ[𝓝 x] fun y => fderiv ℂ f y w := by
      filter_upwards [hU.mem_nhds hx] with y hy using (hfd y hy w).symm
    exact (hca.congr hev).continuousWithinAt
  · intro x hx v
    have hnb : {t : ℂ | x + t • v ∈ U} ∈ 𝓝 (0 : ℂ) := by
      have hcont : Continuous (fun t : ℂ => x + t • v) := by fun_prop
      exact hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
    have hev : (fun t : ℂ => fderiv ℂ f (x + t • v)) =ᶠ[𝓝 0] fun t => ∑ i,
        ContinuousLinearMap.smulRightL ℂ E F
          (LinearMap.toContinuousLinearMap ((Module.finBasis ℂ E).coord i))
          (lineDeriv ℂ f (x + t • v) (Module.finBasis ℂ E i)) := by
      filter_upwards [hnb] with t ht
      rw [clm_eq_sum_basis (fderiv ℂ f (x + t • v))]
      simp only [hfd _ ht]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    refine DifferentiableAt.fun_sum (u := Finset.univ) fun i _ => ?_
    exact (ContinuousLinearMap.differentiableAt (ContinuousLinearMap.smulRightL ℂ E F
      (LinearMap.toContinuousLinearMap ((Module.finBasis ℂ E).coord i)))).comp (0 : ℂ)
      (differentiableAt_lineDeriv_line hU hc h hx v _)

private theorem contDiffOn_of_lines (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : E → F} {U : Set E}, IsOpen U → ContinuousOn f U →
    (∀ x ∈ U, ∀ v, DifferentiableAt ℂ (fun t : ℂ => f (x + t • v)) 0) → ContDiffOn ℂ n f U := by
  induction n with
  | zero => intro F _ _ _ f U _ hc _; simpa using hc
  | succ n ih =>
    intro F _ _ _ f U hU hc h
    obtain ⟨hd, hc', hl⟩ := differentiableOn_of_lines hU hc h
    have : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
    rw [this, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨hd, by simp, ih hU hc' hl⟩

private theorem osgood_lines {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {U : Set E} (hU : IsOpen U) (hc : ContinuousOn f U)
    (h : ∀ x ∈ U, ∀ v, DifferentiableAt ℂ (fun t : ℂ => f (x + t • v)) 0) :
    AnalyticOnNhd ℂ f U :=
  TaylorSeries.analyticOnNhd_of_contDiffOn hU fun n => contDiffOn_of_lines n hU hc h

private theorem osgood {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {U : Set E} (hU : IsOpen U) (h : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  refine osgood_lines hU h.continuousOn fun x hx v => ?_
  have hf : DifferentiableAt ℂ f (x + (0 : ℂ) • v) := by
    simpa using h.differentiableAt (hU.mem_nhds hx)
  exact hf.comp (0 : ℂ) ((differentiableAt_const _).add (differentiableAt_id.smul_const v))

end OsgoodLemma

theorem osgoodLemmas_holds : OsgoodLemmasOf := fun {_} =>
  ⟨fun hU h => OsgoodLemma.osgood hU h, fun hU hc h => OsgoodLemma.osgood_lines hU hc h⟩

end AbcNumberFields.Torelli
