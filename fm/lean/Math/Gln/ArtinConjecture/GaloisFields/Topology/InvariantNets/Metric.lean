import Gln.ArtinConjecture.GaloisFields.Topology.KoecherCells.Statements

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.HilbertMetricContinuity
open Classical Pointwise Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Set E}

lemma cl_add (h : ArtinGalois.TFan.OpenCone Ω) {a b : E} (ha : a ∈ closure Ω) (hb : b ∈ closure Ω) :
    a + b ∈ closure Ω := by
  have hadd : ∀ u ∈ Ω, ∀ v ∈ Ω, u + v ∈ Ω := by
    intro u hu v hv
    have hm : (1/2 : ℝ) • u + (1/2 : ℝ) • v ∈ Ω := h.2.1 hu hv (by norm_num) (by norm_num) (by norm_num)
    have := h.2.2.2.2.1 _ hm 2 (by norm_num)
    convert this using 1
    rw [smul_add, smul_smul, smul_smul]; norm_num
  exact map_mem_closure₂ (f := fun u v : E => u + v) continuous_add ha hb hadd

lemma cl_smul (h : ArtinGalois.TFan.OpenCone Ω) {t : ℝ} (ht : 0 < t) {a : E} (ha : a ∈ closure Ω) :
    t • a ∈ closure Ω :=
  map_mem_closure (continuous_const_smul t) ha (fun u hu => h.2.2.2.2.1 u hu t ht)

lemma zero_mem (h : ArtinGalois.TFan.OpenCone Ω) : (0 : E) ∈ closure Ω := by
  obtain ⟨a, ha⟩ := h.2.2.1
  have ht : Tendsto (fun t : ℝ => t • a) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • a) (𝓝 0) (𝓝 ((0:ℝ) • a)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t (htp : 0 < t)
  exact h.2.2.2.2.1 a ha t htp

lemma nonneg_of (h : ArtinGalois.TFan.OpenCone Ω) {x : E} (hx : x ∈ Ω) {t : ℝ} (ht : t • x ∈ closure Ω) :
    0 ≤ t := by
  by_contra hneg
  have hneg : t < 0 := lt_of_not_ge hneg
  have hpos : 0 < -t⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hneg)
  have h1 : -x ∈ closure Ω := by
    have := cl_smul h hpos ht
    convert this using 1
    rw [smul_smul, neg_mul, inv_mul_cancel₀ (ne_of_lt hneg), neg_smul, one_smul]
  have := h.2.2.2.2.2 x (subset_closure hx) h1
  exact h.2.2.2.1 (this ▸ hx)

lemma exists_mem (h : ArtinGalois.TFan.OpenCone Ω) (x : E) {y : E} (hy : y ∈ Ω) :
    ∃ M : ℝ, 0 < M ∧ M • y - x ∈ Ω := by
  have ht : Tendsto (fun M : ℝ => y - M⁻¹ • x) atTop (𝓝 y) := by
    have := tendsto_const_nhds (x := y) |>.sub ((tendsto_inv_atTop_zero : Tendsto (fun M : ℝ => M⁻¹) atTop (𝓝 0)).smul_const x)
    simpa using this
  obtain ⟨M, hM1, hM2⟩ := ((ht.eventually (h.1.mem_nhds hy)).and (eventually_gt_atTop 0)).exists
  refine ⟨M, hM2, ?_⟩
  have := h.2.2.2.2.1 _ hM1 M hM2
  convert this using 1
  rw [smul_sub, smul_smul, mul_inv_cancel₀ hM2.ne', one_smul]

lemma upperRatio_le (h : ArtinGalois.TFan.OpenCone Ω) {x y : E} {M : ℝ} (hM : 0 < M) (hm : M • y - x ∈ closure Ω) :
    ArtinGalois.TFanR.birkhoffGauge Ω x y ≤ M :=
  csInf_le ⟨0, fun _ hb => hb.1.le⟩ ⟨hM, hm⟩

lemma upperRatio_pos_and_attained (h : ArtinGalois.TFan.OpenCone Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    0 < ArtinGalois.TFanR.birkhoffGauge Ω x y ∧ ArtinGalois.TFanR.birkhoffGauge Ω x y • y - x ∈ closure Ω := by
  have hz : ∀ M : ℝ, M • y - x ∈ closure Ω → M ≠ 0 := by
    rintro M hM rfl
    have : (-1 : ℝ) • x ∈ closure Ω := by simpa using hM
    have := nonneg_of h hx this
    norm_num at this
  have heq : {M : ℝ | 0 < M ∧ M • y - x ∈ closure Ω} =
      {M : ℝ | 0 ≤ M} ∩ {M : ℝ | M • y - x ∈ closure Ω} := by
    ext M
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.le, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨lt_of_le_of_ne h1 (hz M h2).symm, h2⟩
  have hcl : IsClosed ({M : ℝ | 0 ≤ M} ∩ {M : ℝ | M • y - x ∈ closure Ω}) :=
    (isClosed_le continuous_const continuous_id).inter
      (isClosed_closure.preimage (by fun_prop))
  obtain ⟨M, hM, hMm⟩ := exists_mem h x hy
  have hne : ({M : ℝ | 0 ≤ M} ∩ {M : ℝ | M • y - x ∈ closure Ω}).Nonempty :=
    ⟨M, hM.le, subset_closure hMm⟩
  have hbd : BddBelow ({M : ℝ | 0 ≤ M} ∩ {M : ℝ | M • y - x ∈ closure Ω}) :=
    ⟨0, fun _ hb => hb.1⟩
  have hmem := hcl.csInf_mem hne hbd
  have hu : ArtinGalois.TFanR.birkhoffGauge Ω x y = sInf ({M : ℝ | 0 ≤ M} ∩ {M : ℝ | M • y - x ∈ closure Ω}) := by
    unfold ArtinGalois.TFanR.birkhoffGauge; rw [heq]
  rw [hu]
  exact ⟨lt_of_le_of_ne hmem.1 (hz _ hmem.2).symm, hmem.2⟩

lemma prod_ge (h : ArtinGalois.TFan.OpenCone Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    1 ≤ ArtinGalois.TFanR.birkhoffGauge Ω x y * ArtinGalois.TFanR.birkhoffGauge Ω y x := by
  obtain ⟨hm, hm1⟩ := upperRatio_pos_and_attained h hx hy
  obtain ⟨_, hn1⟩ := upperRatio_pos_and_attained h hy hx
  have hmem := cl_add h (cl_smul h hm hn1) hm1
  have : (ArtinGalois.TFanR.birkhoffGauge Ω x y * ArtinGalois.TFanR.birkhoffGauge Ω y x - 1) • x ∈ closure Ω := by
    convert hmem using 1
    rw [sub_smul, one_smul, smul_sub, smul_smul]; abel
  linarith [nonneg_of h hx this]

lemma tri (h : ArtinGalois.TFan.OpenCone Ω) {x y z : E} (hx : x ∈ Ω) (hy : y ∈ Ω) (hz : z ∈ Ω) :
    ArtinGalois.TFanR.birkhoffGauge Ω x z ≤ ArtinGalois.TFanR.birkhoffGauge Ω x y * ArtinGalois.TFanR.birkhoffGauge Ω y z := by
  obtain ⟨hm, hm1⟩ := upperRatio_pos_and_attained h hx hy
  obtain ⟨hn, hn1⟩ := upperRatio_pos_and_attained h hy hz
  apply upperRatio_le h (mul_pos hm hn)
  have hmem := cl_add h (cl_smul h hm hn1) hm1
  convert hmem using 1
  rw [smul_sub, smul_smul]; abel

lemma upperRatio_self (h : ArtinGalois.TFan.OpenCone Ω) {x : E} (hx : x ∈ Ω) : ArtinGalois.TFanR.birkhoffGauge Ω x x = 1 := by
  apply le_antisymm
  · apply upperRatio_le h one_pos
    rw [one_smul, sub_self]; exact zero_mem h
  · obtain ⟨_, hm1⟩ := upperRatio_pos_and_attained h hx hx
    have : (ArtinGalois.TFanR.birkhoffGauge Ω x x - 1) • x ∈ closure Ω := by
      rw [sub_smul, one_smul]; exact hm1
    linarith [nonneg_of h hx this]

lemma near (h : ArtinGalois.TFan.OpenCone Ω) {y : E} (hy : y ∈ Ω) {a : ℝ} (ha : 1 < a) :
    ∀ᶠ y' in 𝓝 y, y' ∈ Ω ∧ ArtinGalois.TFanR.birkhoffGauge Ω y y' < a ∧ ArtinGalois.TFanR.birkhoffGauge Ω y' y < a := by
  set M : ℝ := (1 + a) / 2 with hMdef
  have hM1 : 1 < M := by rw [hMdef]; linarith
  have hMa : M < a := by rw [hMdef]; linarith
  have hM0 : 0 < M := by linarith
  have hMy : (M - 1) • y ∈ Ω := h.2.2.2.2.1 y hy _ (by linarith)
  have e1 : ∀ᶠ y' in 𝓝 y, M • y' - y ∈ Ω := by
    have hc : ContinuousAt (fun y' : E => M • y' - y) y := by fun_prop
    apply hc.eventually_mem
    apply h.1.mem_nhds
    convert hMy using 1
    rw [sub_smul, one_smul]
  have e2 : ∀ᶠ y' in 𝓝 y, M • y - y' ∈ Ω := by
    have hc : ContinuousAt (fun y' : E => M • y - y') y := by fun_prop
    apply hc.eventually_mem
    apply h.1.mem_nhds
    convert hMy using 1
    rw [sub_smul, one_smul]
  filter_upwards [h.1.mem_nhds hy, e1, e2] with y' h0 h1 h2
  exact ⟨h0, (upperRatio_le h hM0 (subset_closure h1)).trans_lt hMa,
    (upperRatio_le h hM0 (subset_closure h2)).trans_lt hMa⟩

lemma tend_both (h : ArtinGalois.TFan.OpenCone Ω) {y : E} (hy : y ∈ Ω) :
    Tendsto (fun y' => ArtinGalois.TFanR.birkhoffGauge Ω y y') (𝓝 y) (𝓝 1) ∧
      Tendsto (fun y' => ArtinGalois.TFanR.birkhoffGauge Ω y' y) (𝓝 y) (𝓝 1) := by
  have low : ∀ a : ℝ, a < 1 → ∀ᶠ y' in 𝓝 y,
      a < ArtinGalois.TFanR.birkhoffGauge Ω y y' ∧ a < ArtinGalois.TFanR.birkhoffGauge Ω y' y := by
    intro a ha
    rcases le_or_gt a 0 with ha0 | ha0
    · filter_upwards [h.1.mem_nhds hy] with y' hy'
      exact ⟨lt_of_le_of_lt ha0 (upperRatio_pos_and_attained h hy hy').1, lt_of_le_of_lt ha0 (upperRatio_pos_and_attained h hy' hy).1⟩
    · have h1a : 1 < 1 / a := by rw [lt_div_iff₀ ha0]; linarith
      filter_upwards [near h hy h1a] with y' ⟨hy', hu1, hu2⟩
      have p1 := (upperRatio_pos_and_attained h hy hy').1
      have p2 := (upperRatio_pos_and_attained h hy' hy).1
      have g := prod_ge h hy hy'
      rw [lt_div_iff₀ ha0] at hu1 hu2
      constructor <;> nlinarith
  refine ⟨tendsto_order.2 ⟨fun a ha => (low a ha).mono fun _ hh => hh.1,
    fun a ha => (near h hy ha).mono fun _ hh => hh.2.1⟩,
    tendsto_order.2 ⟨fun a ha => (low a ha).mono fun _ hh => hh.2,
    fun a ha => (near h hy ha).mono fun _ hh => hh.2.2⟩⟩

lemma continuousOn_upperRatio (h : ArtinGalois.TFan.OpenCone Ω) :
    ContinuousOn (fun p : E × E => ArtinGalois.TFanR.birkhoffGauge Ω p.1 p.2) (Ω ×ˢ Ω) := by
  rw [(h.1.prod h.1).continuousOn_iff]
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  show Tendsto (fun p : E × E => ArtinGalois.TFanR.birkhoffGauge Ω p.1 p.2) (𝓝 (x, y)) (𝓝 (ArtinGalois.TFanR.birkhoffGauge Ω x y))
  have hA : Tendsto (fun p : E × E => ArtinGalois.TFanR.birkhoffGauge Ω p.1 x) (𝓝 (x, y)) (𝓝 1) :=
    (tend_both h hx).2.comp (continuous_fst.tendsto (x, y))
  have hC : Tendsto (fun p : E × E => ArtinGalois.TFanR.birkhoffGauge Ω x p.1) (𝓝 (x, y)) (𝓝 1) :=
    (tend_both h hx).1.comp (continuous_fst.tendsto (x, y))
  have hB : Tendsto (fun p : E × E => ArtinGalois.TFanR.birkhoffGauge Ω y p.2) (𝓝 (x, y)) (𝓝 1) :=
    (tend_both h hy).1.comp (continuous_snd.tendsto (x, y))
  have hD : Tendsto (fun p : E × E => ArtinGalois.TFanR.birkhoffGauge Ω p.2 y) (𝓝 (x, y)) (𝓝 1) :=
    (tend_both h hy).2.comp (continuous_snd.tendsto (x, y))
  have hlow : Tendsto (fun p : E × E => ArtinGalois.TFanR.birkhoffGauge Ω x y /
      (ArtinGalois.TFanR.birkhoffGauge Ω x p.1 * ArtinGalois.TFanR.birkhoffGauge Ω p.2 y)) (𝓝 (x, y)) (𝓝 (ArtinGalois.TFanR.birkhoffGauge Ω x y)) := by
    have := tendsto_const_nhds (x := ArtinGalois.TFanR.birkhoffGauge Ω x y) |>.div (hC.mul hD) (by norm_num)
    rw [mul_one, div_one] at this
    exact this
  have hup : Tendsto (fun p : E × E => ArtinGalois.TFanR.birkhoffGauge Ω p.1 x *
      (ArtinGalois.TFanR.birkhoffGauge Ω x y * ArtinGalois.TFanR.birkhoffGauge Ω y p.2)) (𝓝 (x, y)) (𝓝 (ArtinGalois.TFanR.birkhoffGauge Ω x y)) := by
    have := hA.mul (tendsto_const_nhds (x := ArtinGalois.TFanR.birkhoffGauge Ω x y) |>.mul hB)
    simpa using this
  have hev : ∀ᶠ p : E × E in 𝓝 (x, y), p.1 ∈ Ω ∧ p.2 ∈ Ω :=
    (h.1.prod h.1).mem_nhds ⟨hx, hy⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [hev] with p ⟨h1, h2⟩
    have pC := (upperRatio_pos_and_attained h hx h1).1
    have pD := (upperRatio_pos_and_attained h h2 hy).1
    rw [div_le_iff₀ (mul_pos pC pD)]
    have t1 := tri h hx h1 hy
    have t2 := tri h h1 h2 hy
    calc ArtinGalois.TFanR.birkhoffGauge Ω x y ≤ ArtinGalois.TFanR.birkhoffGauge Ω x p.1 * ArtinGalois.TFanR.birkhoffGauge Ω p.1 y := t1
      _ ≤ ArtinGalois.TFanR.birkhoffGauge Ω x p.1 * (ArtinGalois.TFanR.birkhoffGauge Ω p.1 p.2 * ArtinGalois.TFanR.birkhoffGauge Ω p.2 y) :=
          mul_le_mul_of_nonneg_left t2 pC.le
      _ = _ := by ring
  · filter_upwards [hev] with p ⟨h1, h2⟩
    have t1 := tri h h1 hx h2
    have t2 := tri h hx hy h2
    exact t1.trans (mul_le_mul_of_nonneg_left t2 (upperRatio_pos_and_attained h h1 hx).1.le)

end ArtinGaloisProofs.HilbertMetricContinuity

open ArtinGaloisProofs.HilbertMetricContinuity in
theorem ArtinGalois.TFanR.coneDistPseudometric_holds : ArtinGalois.TFanR.ConeDistPseudometric := by
  unfold ArtinGalois.TFanR.ConeDistPseudometric
  intro E _ _ _ Ω h
  refine ⟨fun x hx y hy => ⟨?_, ?_⟩, fun x hx => ?_, fun x hx y hy z hz => ?_, ?_⟩
  · unfold ArtinGalois.TFanR.hd; rw [mul_comm]
  · unfold ArtinGalois.TFanR.hd; exact Real.log_nonneg (prod_ge h hx hy)
  · unfold ArtinGalois.TFanR.hd; rw [upperRatio_self h hx]; simp
  · unfold ArtinGalois.TFanR.hd
    have pxy := (upperRatio_pos_and_attained h hx hy).1
    have pyx := (upperRatio_pos_and_attained h hy hx).1
    have pyz := (upperRatio_pos_and_attained h hy hz).1
    have pzy := (upperRatio_pos_and_attained h hz hy).1
    have pxz := (upperRatio_pos_and_attained h hx hz).1
    have pzx := (upperRatio_pos_and_attained h hz hx).1
    rw [← Real.log_mul (mul_pos pxy pyx).ne' (mul_pos pyz pzy).ne']
    apply Real.log_le_log (mul_pos pxz pzx)
    calc ArtinGalois.TFanR.birkhoffGauge Ω x z * ArtinGalois.TFanR.birkhoffGauge Ω z x
        ≤ (ArtinGalois.TFanR.birkhoffGauge Ω x y * ArtinGalois.TFanR.birkhoffGauge Ω y z) * (ArtinGalois.TFanR.birkhoffGauge Ω z y * ArtinGalois.TFanR.birkhoffGauge Ω y x) :=
          mul_le_mul (tri h hx hy hz) (tri h hz hy hx) pzx.le (mul_pos pxy pyz).le
      _ = _ := by ring
  · unfold ArtinGalois.TFanR.hd
    have hc := continuousOn_upperRatio h
    have hm : Set.MapsTo Prod.swap (Ω ×ˢ Ω) (Ω ×ˢ Ω) := fun p hp => ⟨hp.2, hp.1⟩
    have hc' := hc.comp continuous_swap.continuousOn hm
    simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] at hc'
    exact (hc.mul hc').log (fun p hp => (mul_pos (upperRatio_pos_and_attained h hp.1 hp.2).1 (upperRatio_pos_and_attained h hp.2 hp.1).1).ne')
