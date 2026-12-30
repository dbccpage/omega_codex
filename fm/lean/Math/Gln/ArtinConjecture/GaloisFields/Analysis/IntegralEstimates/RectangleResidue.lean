import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Set
noncomputable section
namespace ArtinGaloisProofs.A6Shift

def bd (F : ℂ → ℂ) (a b u v : ℝ) : ℂ :=
  I * (∫ t in u..v, F (b + t * I)) - I * (∫ t in u..v, F (a + t * I)) + (∫ x in a..b, F (x + u * I)) -
    (∫ x in a..b, F (x + v * I))

theorem bd_zero {F : ℂ → ℂ} {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v)
    (h : DifferentiableOn ℂ F {z | a ≤ z.re ∧ z.re ≤ b ∧ u ≤ z.im ∧ z.im ≤ v}) : bd F a b u v = 0 := by
  have key := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a, u⟩ ⟨b, v⟩ (h.mono (by
    intro z hz
    rw [Complex.mem_reProdIm, uIcc_of_le (by simpa using hab), uIcc_of_le (by simpa using huv)] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩))
  simp only [smul_eq_mul] at key
  unfold bd
  rw [← key]
  ring

theorem hasDerivAt_log_add_mul {p d : ℂ} {t : ℝ} (h : p + t * d ∈ Complex.slitPlane) :
    HasDerivAt (fun x : ℝ => Complex.log (p + x * d)) (d / (p + t * d)) t := by
  have h1 : HasDerivAt (fun x : ℝ => p + x * d) d t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const d).const_add p
  exact h1.clog_real h

theorem int_seg {p d : ℂ} {u v : ℝ} (huv : u ≤ v) (h : ∀ t ∈ Icc u v, p + t * d ∈ Complex.slitPlane) :
    d * ∫ t in u..v, 1 / (p + t * d) = Complex.log (p + v * d) - Complex.log (p + u * d) := by
  rw [← intervalIntegral.integral_const_mul]
  simp only [mul_one_div]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => Complex.log (p + x * d)) (fun t ht => hasDerivAt_log_add_mul (h t ?_)) ?_
  · rwa [uIcc_of_le huv] at ht
  · refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun t ht => Complex.slitPlane_ne_zero (h t ?_)
    rwa [uIcc_of_le huv] at ht

theorem bd_inv {a b u v : ℝ} {w : ℂ} (h1 : a < w.re) (h2 : w.re < b) (h3 : u < w.im) (h4 : w.im < v) :
    bd (fun z => 1 / (z - w)) a b u v = 2 * Real.pi * I := by
  have hab : a ≤ b := by linarith
  have huv : u ≤ v := by linarith
  have e1 : I * (∫ t in u..v, 1 / (((b : ℂ) + t * I) - w)) =
      Complex.log (b + v * I - w) - Complex.log (b + u * I - w) := by
    have := int_seg (p := (b : ℂ) - w) (d := I) huv (fun t _ => by
      rw [Complex.mem_slitPlane_iff]; left; simpa using h2)
    simpa only [sub_add_eq_add_sub] using this
  have e2 : I * (∫ t in u..v, 1 / (((a : ℂ) + t * I) - w)) =
      Complex.log (-(a + v * I - w)) - Complex.log (-(a + u * I - w)) := by
    have := int_seg (p := w - (a : ℂ)) (d := -I) huv (fun t _ => by
      rw [Complex.mem_slitPlane_iff]; left; simpa using h1)
    have e : ∀ t : ℝ, w - (a : ℂ) + (t : ℂ) * -I = -(a + t * I - w) := fun t => by ring
    simp only [e, div_neg, intervalIntegral.integral_neg, neg_mul_neg] at this
    exact this
  have e3 : (∫ x in a..b, 1 / (((x : ℂ) + u * I) - w)) =
      Complex.log (b + u * I - w) - Complex.log (a + u * I - w) := by
    have := int_seg (p := (u : ℂ) * I - w) (d := 1) hab (fun t _ => by
      rw [Complex.mem_slitPlane_iff]; right; simp; intro; linarith)
    have e : ∀ t : ℝ, (u : ℂ) * I - w + (t : ℂ) * 1 = t + u * I - w := fun t => by ring
    simpa only [e, one_mul] using this
  have e4 : (∫ x in a..b, 1 / (((x : ℂ) + v * I) - w)) =
      Complex.log (b + v * I - w) - Complex.log (a + v * I - w) := by
    have := int_seg (p := (v : ℂ) * I - w) (d := 1) hab (fun t _ => by
      rw [Complex.mem_slitPlane_iff]; right; simp; intro; linarith)
    have e : ∀ t : ℝ, (v : ℂ) * I - w + (t : ℂ) * 1 = t + v * I - w := fun t => by ring
    simpa only [e, one_mul] using this
  unfold bd
  rw [e1, e2, e3, e4]
  have hv' : 0 < (a + v * I - w : ℂ).im := by simp; linarith
  have hu' : (a + u * I - w : ℂ).im < 0 := by simp; linarith
  simp only [Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hv',
    Complex.arg_neg_eq_arg_add_pi_of_im_neg hu']
  push_cast
  ring

theorem decomp {U : Set ℂ} (hU : IsOpen U) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G U) :
    ∀ Z : Finset ℂ, (↑Z ⊆ U) → ∃ (c : ℂ → ℂ) (H : ℂ → ℂ), DifferentiableOn ℂ H U ∧
      ∀ z, G z = (∑ w ∈ Z, c w * ∏ w' ∈ Z.erase w, (z - w')) + (∏ w ∈ Z, (z - w)) * H z := by
  classical
  intro Z
  induction Z using Finset.induction with
  | empty => intro _; exact ⟨0, G, hG, by simp⟩
  | @insert v Z hv ih =>
    intro hZ
    rw [Finset.coe_insert, Set.insert_subset_iff] at hZ
    obtain ⟨c, H, hH, hGe⟩ := ih hZ.2
    refine ⟨fun w => if w = v then H v - ∑ w' ∈ Z, c w' / (w' - v) else c w / (w - v), dslope H v,
      (Complex.differentiableOn_dslope (hU.mem_nhds hZ.1)).2 hH, fun z => ?_⟩
    have hd : H z = H v + (z - v) * dslope H v z := by
      have := sub_smul_dslope H v z
      rw [smul_eq_mul] at this
      rw [this]; ring
    have hs : ∀ w ∈ Z, (if w = v then H v - ∑ w' ∈ Z, c w' / (w' - v) else c w / (w - v)) *
        ∏ w' ∈ (insert v Z).erase w, (z - w') =
        c w * (∏ w' ∈ Z.erase w, (z - w')) + c w / (w - v) * ∏ w' ∈ Z, (z - w') := by
      intro w hw
      have hne : w ≠ v := fun e => hv (e ▸ hw)
      rw [if_neg hne, Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [hv]),
        ← Finset.mul_prod_erase Z _ hw]
      have : w - v ≠ 0 := sub_ne_zero.2 hne
      field_simp
      ring
    rw [Finset.sum_insert hv, Finset.prod_insert hv]
    dsimp only
    rw [if_pos rfl, Finset.erase_insert hv, Finset.sum_congr rfl hs,
      Finset.sum_add_distrib, ← Finset.sum_mul, hGe z, hd]
    ring

theorem rectRes {G : ℂ → ℂ} {a b u v : ℝ} {Z : Finset ℂ} (hab : a ≤ b) (huv : u ≤ v)
    (hG : AnalyticOnNhd ℂ G {z | a ≤ z.re ∧ z.re ≤ b ∧ u ≤ z.im ∧ z.im ≤ v})
    (hZ : ∀ z ∈ Z, a < z.re ∧ z.re < b ∧ u < z.im ∧ z.im < v) :
    bd (fun z => G z / ∏ w ∈ Z, (z - w)) a b u v =
      2 * Real.pi * I * ∑ w ∈ Z, G w / ∏ w' ∈ Z.erase w, (w - w') := by
  classical
  have hZU : ↑Z ⊆ {z | AnalyticAt ℂ G z} := fun z hz =>
    hG z ⟨(hZ z hz).1.le, (hZ z hz).2.1.le, (hZ z hz).2.2.1.le, (hZ z hz).2.2.2.le⟩
  obtain ⟨c, H, hH, hGe⟩ := decomp (isOpen_analyticAt ℂ G)
    (fun z hz => (hz : AnalyticAt ℂ G z).differentiableAt.differentiableWithinAt) Z hZU
  have hc : ∀ w ∈ Z, G w / ∏ w' ∈ Z.erase w, (w - w') = c w := by
    intro w hw
    have hp : ∏ w' ∈ Z.erase w, (w - w') ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun x hx => sub_ne_zero.2 (Finset.ne_of_mem_erase hx).symm
    rw [div_eq_iff hp, hGe w, Finset.prod_eq_zero hw (sub_self w), Finset.sum_eq_single w]
    · ring
    · intro x _ hx
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hx.symm, hw⟩) (sub_self w)]
      ring
    · exact fun h => absurd hw h
  rw [Finset.sum_congr rfl hc]
  set S : Set ℂ := {z | a ≤ z.re ∧ z.re ≤ b ∧ u ≤ z.im ∧ z.im ≤ v}
  have hval : ∀ z, (∀ w ∈ Z, z ≠ w) →
      G z / ∏ w ∈ Z, (z - w) = (∑ w ∈ Z, c w * (1 / (z - w))) + H z := by
    intro z hz
    have hp : ∀ w ∈ Z, z - w ≠ 0 := fun w hw => sub_ne_zero.2 (hz w hw)
    rw [div_eq_iff (Finset.prod_ne_zero_iff.2 hp), hGe z, add_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [← Finset.mul_prod_erase Z _ hw, mul_assoc, ← mul_assoc (1 / (z - w)), one_div_mul_cancel (hp w hw), one_mul]
    · ring
  have hHc : ContinuousOn H S := hH.continuousOn.mono hG
  have side : ∀ (γ : ℝ → ℂ) (p q : ℝ), p ≤ q → Continuous γ →
      (∀ t ∈ Icc p q, γ t ∈ S ∧ ∀ w ∈ Z, γ t ≠ w) →
      ∫ t in p..q, G (γ t) / ∏ w ∈ Z, (γ t - w) =
        (∑ w ∈ Z, c w * ∫ t in p..q, 1 / (γ t - w)) + ∫ t in p..q, H (γ t) := by
    intro γ p q hpq hγ hγS
    have hI : ∀ w ∈ Z, IntervalIntegrable (fun t => c w * (1 / (γ t - w))) volume p q := by
      intro w hw
      refine ContinuousOn.intervalIntegrable (continuousOn_const.mul (continuousOn_const.div
        (hγ.sub continuous_const).continuousOn ?_))
      intro t ht
      rw [uIcc_of_le hpq] at ht
      exact sub_ne_zero.2 ((hγS t ht).2 w hw)
    have hIH : IntervalIntegrable (fun t => H (γ t)) volume p q := by
      refine ContinuousOn.intervalIntegrable (hHc.comp hγ.continuousOn ?_)
      intro t ht
      rw [uIcc_of_le hpq] at ht
      exact (hγS t ht).1
    rw [intervalIntegral.integral_congr (g := fun t => (∑ w ∈ Z, c w * (1 / (γ t - w))) + H (γ t))
      (fun t ht => hval _ (hγS t (by rwa [uIcc_of_le hpq] at ht)).2),
      intervalIntegral.integral_add (by simpa only [Finset.sum_fn] using IntervalIntegrable.sum Z hI) hIH,
      intervalIntegral.integral_finsetSum hI]
    simp only [intervalIntegral.integral_const_mul]
  have s1 := side (fun t => b + t * I) u v huv (by fun_prop) (fun t ht => ⟨by simp [S, hab, ht.1, ht.2],
    fun w hw e => by have := congrArg Complex.re e; simp at this; linarith [(hZ w hw).2.1]⟩)
  have s2 := side (fun t => a + t * I) u v huv (by fun_prop) (fun t ht => ⟨by simp [S, hab, ht.1, ht.2],
    fun w hw e => by have := congrArg Complex.re e; simp at this; linarith [(hZ w hw).1]⟩)
  have s3 := side (fun x => x + u * I) a b hab (by fun_prop) (fun t ht => ⟨by simp [S, huv, ht.1, ht.2],
    fun w hw e => by have := congrArg Complex.im e; simp at this; linarith [(hZ w hw).2.2.1]⟩)
  have s4 := side (fun x => x + v * I) a b hab (by fun_prop) (fun t ht => ⟨by simp [S, huv, ht.1, ht.2],
    fun w hw e => by have := congrArg Complex.im e; simp at this; linarith [(hZ w hw).2.2.2]⟩)
  have e : bd (fun z => G z / ∏ w ∈ Z, (z - w)) a b u v =
      (∑ w ∈ Z, c w * bd (fun z => 1 / (z - w)) a b u v) + bd H a b u v := by
    simp only [bd, s1, s2, s3, s4, mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [mul_left_comm I]
    ring
  rw [e, bd_zero hab huv (hH.mono hG), add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨p1, p2, p3, p4⟩ := hZ w hw
  rw [bd_inv p1 p2 p3 p4]
  ring

theorem line_int {G : ℂ → ℂ} {a b : ℝ} {z₀ : ℂ} {w : ℝ → ℝ} {c : ℝ}
    (hG : AnalyticOnNhd ℂ G {z | a ≤ z.re ∧ z.re ≤ b}) (hw : Integrable w) (hc : a ≤ c ∧ c ≤ b) (hne : c ≠ z₀.re)
    (hb : ∀ t : ℝ, ‖G (c + t * I) / (c + t * I - z₀)‖ ≤ w t) :
    Integrable fun t : ℝ => G (c + t * I) / (c + t * I - z₀) := by
  refine hw.mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall hb)
  refine Continuous.div (hG.continuousOn.comp_continuous (by fun_prop) fun t => by simp [hc.1, hc.2])
    (by fun_prop) fun t e => hne ?_
  have := congrArg Complex.re e
  simp at this
  linarith

theorem horiz {G : ℂ → ℂ} {a b : ℝ} {z₀ : ℂ} {w : ℝ → ℝ} (hab : a ≤ b) (hw : Tendsto w (cocompact ℝ) (𝓝 0))
    (hb : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → (1 ≤ |z.im - z₀.im| ∨ z.re = a ∨ z.re = b) → ‖G z / (z - z₀)‖ ≤ w z.im)
    {l : Filter ℝ} (hl : l ≤ cocompact ℝ) :
    Tendsto (fun T : ℝ => ∫ x in a..b, G (x + T * I) / (x + T * I - z₀)) l (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun T => w T * |b - a|) ?_ (by simpa using (hw.mono_left hl).mul_const |b - a|)
  have hev : ∀ᶠ T in cocompact ℝ, 1 + |z₀.im| ≤ |T| := tendsto_norm_cocompact_atTop.eventually_ge_atTop _
  filter_upwards [hl hev] with T hT
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [uIoc_of_le hab] at hx
  have := hb (x + T * I) (by simpa using hx.1.le) (by simpa using hx.2)
    (Or.inl (by simp; linarith [abs_sub_abs_le_abs_sub T z₀.im]))
  simpa using this

end ArtinGaloisProofs.A6Shift

open ArtinGaloisProofs.A6Shift

theorem ArtinGalois.MeanValueTheory.rectRes_holds : ArtinGalois.MeanValueTheory.RectRes := by
  intro G a b u v Z hab huv hG hZ
  exact rectRes hab huv hG hZ

theorem ArtinGalois.MeanValueTheory.vShift_holds : ArtinGalois.MeanValueTheory.VShift := by
  intro G a b z₀ r w ha hb hG hw hw0 hbd hr
  have hab : a ≤ b := by linarith
  have ia := line_int hG hw ⟨le_rfl, hab⟩ ha.ne (fun t => by
    simpa using hbd (a + t * I) (by simp) (by simpa using hab) (by simp))
  have ib := line_int hG hw ⟨hab, le_rfl⟩ hb.ne' (fun t => by
    simpa using hbd (b + t * I) (by simpa using hab) (by simp) (by simp))
  have l1 := intervalIntegral_tendsto_integral ia tendsto_neg_atTop_atBot tendsto_id
  have l2 := intervalIntegral_tendsto_integral ib tendsto_neg_atTop_atBot tendsto_id
  have l3 := (horiz (G := G) hab hw0 hbd (l := atBot) atBot_le_cocompact).comp tendsto_neg_atTop_atBot
  have l4 := horiz (G := G) hab hw0 hbd (l := atTop) atTop_le_cocompact
  have lim := (((l2.const_mul I).sub (l1.const_mul I)).add l3).sub l4
  have ev : ∀ᶠ T : ℝ in atTop, bd (fun z => G z / (z - z₀)) a b (-T) T = 2 * Real.pi * I * r := by
    filter_upwards [eventually_gt_atTop |z₀.im|] with T hT
    obtain ⟨h1, h2⟩ := abs_lt.1 hT
    have := rectRes (G := G) (Z := {z₀}) hab (by linarith : -T ≤ T) (hG.mono fun z hz => ⟨hz.1, hz.2.1⟩)
      (by intro z hz; rw [Finset.mem_singleton] at hz; subst hz; exact ⟨ha, hb, h1, h2⟩)
    simpa [hr] using this
  have huniq := tendsto_nhds_unique (lim.congr' (Eventually.of_forall fun T => rfl))
    ((tendsto_const_nhds (x := 2 * (Real.pi : ℂ) * I * r)).congr' (ev.mono fun T h => h.symm))
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination huniq
