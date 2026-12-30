import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.GreenForm
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Lipschitz
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.ExtensionOffGraph

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset Filter Topology

variable {n : ℕ} {x : Point n} {ι : Type} {w : ι → ℝ} {T : ℝ}

def cut (T : ℝ) : Coef n := .of (fun x => Real.smoothTransition ((T + 1) ^ 2 - rho x ^ 2))
  (smooth_comp (F := fun t => Real.smoothTransition ((T + 1) ^ 2 - t)) rho_sq fun _ _ => by fun_prop)

theorem cut_apply : cut T x = Real.smoothTransition ((T + 1) ^ 2 - rho x ^ 2) := rfl

theorem cut_one (h : rho x ≤ T) : cut T x = 1 := by
  rw [cut_apply, Real.smoothTransition.one_of_one_le (by nlinarith [rho_nonneg x])]; rfl

theorem cut_zero (p : 0 ≤ T) (h : T + 1 < rho x) : cut T x = 0 := by rw [cut_apply, Real.smoothTransition.zero_of_nonpos (by nlinarith)]; rfl

def trimmed (T : ℝ) (k : ℕ) : FormOperator n := dil (scale k)⁻¹ * mul (cut T) * dil (scale k) * remainder k

def Wide (T : ℝ) (F : Forms n) : Prop := 0 ≤ T ∧ ∀ k, Supp T (dil (scale k) (remainder k F))

theorem dil_trimmed (k) (F : Forms n) : dil (scale k) (trimmed T k F) = mul (cut T) (dil (scale k) (remainder k F)) := by
  simp only [trimmed, Module.End.mul_apply, dil_dil, mul_inv_cancel₀ (scale_ne k), dil_one]

def greenForm (T : ℝ) (M : ℕ) : FormOperator n := ∑ k ∈ range M, (kappa k + trimmed T k)

def normal (T : ℝ) (V F : Forms n) (M : ℕ) : Forms n := V + d₁ (d₂ (greenForm T M F))

def drift (T : ℝ) (k : ℕ) : FormOperator n := d₁ * (d₂ * trimmed T k) - (small k - ((0 ^ k : ℝ) : ℂ) • (flatten * thomAt k))

def residue (T : ℝ) (V F : Forms n) : Forms n := dil 0 (V - thom F) + series fun k => dil 0 (drift T k F)

theorem isOpen_far (r : ℝ) : IsOpen (dom n ∩ {x | r < rho x}) := continuousOn_rho.isOpen_inter_preimage isOpen_dom isOpen_Ioi

theorem normal_stable (p : 0 ≤ T) (V F : Forms n) {M N} (g : M ≤ N) (hx : x ∈ dom n) (l : (T + 1) * scale M < rho x) :
    normal T V F N x = normal T V F M x := by
  simp only [normal, greenForm, LinearMap.sum_apply, map_sum, Forms.add_apply, Forms.sum_apply]
  refine congrArg _ (sum_subset (range_subset_range.2 g) fun k _ m =>
    vanishes_op (B := d₁ * d₂) (isOpen_far ((T + 1) * scale M)) (ops_le (mul_mem d₁_mem d₂_mem)) (fun x hx l => ?_) x hx l).symm
  have t : T + 1 < rho (zoom (scale k)⁻¹ x) := by
    rw [rho_zoom (inv_pos.2 (scale_pos k)).le, lt_inv_mul_iff₀' (scale_pos k)]
    exact (mul_le_mul_of_nonneg_left (scale_le (by simpa using m)).2 (by linarith)).trans_lt l
  have := (outer_potential_succ k).2 (dil 2⁻¹ F) (zoom (scale k)⁻¹ x) hx (by linarith)
  rw [dil_dil, mul_inv_cancel₀ two_ne_zero, dil_one] at this
  simp only [kappa, trimmed, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, Forms.add_apply, dil_apply (scale k)⁻¹, this,
    mul_apply, cut_zero p t, zero_smul, map_zero, add_zero]

theorem IsFlat.normal_eq {F : Forms n} (f : IsFlat F) (V M) : normal T V F M = V - thom F + ∑ k ∈ range M, drift T k F + thomAt M F := by
  have e (k) : drift T k F = d₁ (d₂ (kappa k F + trimmed T k F)) - (thomAt (k + 1) F - thomAt k F) := by
    simp only [drift, small, add_sub_cancel_left, LinearMap.sub_apply, Module.End.mul_apply, f.kappa_eq, map_sub, map_add, f.del_del_potentialAt]
    abel
  simp only [e]
  rw [sum_sub_distrib, sum_range_sub fun k => thomAt k F]
  simp [normal, greenForm, thomAt]; abel

theorem discardDyTerms_dil_zero (V : Forms n) : discardDyTerms (dil 0 V) = dil 0 V := by
  have z (e) : iY e (dil 0 V) = 0 := Forms.ext fun x _ => by
    have this (k) : contract (idx e (.inr k)) (dil 0 V x) = 0 := by
      ext s; by_cases m : idx e (.inr k) ∈ s <;> simp [ExteriorFockSpace.contract_apply, dil_apply, stretch_apply, m]
    simp [iY, contractOp_apply, this]
  simp [discardDyTerms, ac_apply ((ac_comm _ _).trans (ac_dY_iY _ _)), z]

theorem exists_far (two : 2 ≤ n) (hx : x ∈ dom n) (C) : ∃ a, yAt (x.1, x.2.1, a) = 0 ∧ C < rho (x.1, x.2.1, a) := by
  obtain ⟨s, k, z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Fintype.linearCombination ℂ x.2.1) (by simp; omega))
  let y : Point n := (x.1, x.2.1, Matrix.vecMul s (.of x.1))
  have b (i) : βC i y = s i := βC_of (x := y) hx rfl i
  have r : 0 < rho y := by simp only [rho, b]; exact mul_pos (len_pos z) (len_pos hx.1)
  refine ⟨(zoom ((|C| + 1) / rho y) y).2.2, (yAt_zoom _ y).trans ?_, lt_of_lt_of_eq ?_ (rho_zoom (by positivity) y).symm⟩
  · rw [yAt_eq]; simp only [b]; exact mul_eq_zero_of_right _ k
  · rw [div_mul_cancel₀ _ r.ne']; linarith [le_abs_self C]

theorem Bdd.retract {V : ι → Forms n} (h : Bdd (dom n) w fun i => V i) {K L} (c : IsCompact K) (s : K ⊆ dom n) (l : IsCompact L)
    (z : ∀ b ∈ L, b ≠ 0) : ∃ C ≥ 0, ∀ i, ∀ b ∈ L, ∀ x ∈ K, ‖V i x - V i (Capelli.retract b x)‖ ≤ C * |w i| * (‖detAt x - b‖ + ‖yAt x‖) := by
  have o : ContinuousOn (fun z : ℂ × Point n => Capelli.retract z.1 z.2) (L ×ˢ K) :=
    fun z m => (Capelli.contDiffAt_retract (z := z) (s m.2)).continuousAt.continuousWithinAt
  obtain ⟨C, p, a⟩ := h.lipschitz (c.union ((l.prod c).image_of_continuousOn o))
    (Set.union_subset s (by rintro _ ⟨y, m, rfl⟩; exact Capelli.retract_mem (s m.2) (z _ m.1)))
  let u (x : Point n) : Point n := (fun i k => (invDetCoef * pC i * Capelli.qRowCoef k : Coef n) x, 0, fun k => Capelli.qRowCoef k x)
  have k (h : Coef n) : ContinuousOn h K := fun x m => (h.smooth x (s m)).continuousAt.continuousWithinAt
  obtain ⟨D, d⟩ := c.exists_bound_of_continuousOn (f := u)
    ((continuousOn_pi.2 fun _ => continuousOn_pi.2 fun _ => k _).prodMk (continuousOn_const.prodMk (continuousOn_pi.2 fun _ => k _)))
  refine ⟨C * |D|, by positivity, fun i b m x hx => (a i x (.inl hx) _ (.inr ⟨(b, x), ⟨m, hx⟩, rfl⟩)).trans ?_⟩
  have e : x - Capelli.retract b x = (detAt x - b) • ((u x).1, 0) + yAt x • (0, (u x).2) := by
    have := (s hx).2
    ext <;> simp [Capelli.retract_eq, u]; field_simp; ring
  have t := norm_prod_le_iff.1 ((d x hx).trans (le_abs_self D))
  have : ‖x - Capelli.retract b x‖ ≤ ‖detAt x - b‖ * |D| + ‖yAt x‖ * |D| := by
    grw [e, norm_add_le, norm_smul, norm_smul]; gcongr <;> simp [t.1, t.2]
  grw [this]; linarith

variable [NeZero n]

theorem trimmed_maps : trimmed T ∈ maps n scale rate := Maps.mk fun j _ _ f => by
  obtain ⟨b, s⟩ := Maps.out remainder_spec.2 j f
  constructor <;> simp only [dil_trimmed]
  exacts [b.op (mul_mem_diffOps _), s.imp fun _ s i => (s i).op (mul_mem_diffOps _)]

theorem eventually_wide {F : ι → Forms n} (h : Bdd (dom n) w fun i => F i) : ∀ᶠ T in atTop, ∀ i, Wide T (F i) := by
  obtain ⟨-, C, s⟩ := Maps.out remainder_spec.2 Prod.snd (F := fun a : ι × ℕ => F a.1) (h.reindex Prod.fst)
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop C] with T p l i using ⟨p, fun k => (s (i, k)).mono l⟩

theorem drift_maps : drift T ∈ maps n scale rate := by
  unfold drift
  exact fun_sub_mem ((keeps_d₁ scale_mem).maps ((keeps_d₂ scale_mem).maps trimmed_maps)) (fun_sub_mem small_maps
    (maps_index thomAt_maps id (0 ^ ·) 1 (fun _ _ => by rw [LinearMap.smul_apply, map_smul]; rfl) fun k => by cases k <;> simp [rate]))

theorem sums_drift (F : Forms n) : Sums (fun k => dil 0 (drift T k F)) (series fun k => dil 0 (drift T k F)) := by
  have b : Bdd (dom n) rate fun k => dil 0 (drift T k F) := by simpa only [dil_dil, zero_mul] using (maps_apply (drift_maps (T := T)) F).1.dil 0
  have c := b.index (w' := fun a : Unit × ℕ => (1 : Unit → ℝ) a.1 * rate a.2) Prod.snd 1 (by simp)
  have m : Smooth fun x => ∑' k, dil 0 (drift T k F) x := (c.tsum summable_rate).base.smooth ()
  exact Sums.series (W := .of _ m) ⟨⟨_, summable_rate, b⟩, fun x hx => by rw [Forms.of_apply hx]; exact (c.summable summable_rate () hx).hasSum⟩

theorem dil_residue (V F : Forms n) (t) : dil t (residue T V F) = residue T V F := by
  rw [residue, map_add, dil_dil, mul_zero, ((sums_drift (T := T) F).dil t).unique (by simpa only [dil_dil, mul_zero] using sums_drift (T := T) F)]

section

variable {V F : ι → Forms n} (v : Bdd (dom n) w fun i => V i) (h : Bdd (dom n) w fun i => F i) (f : ∀ i, IsFlat (F i))
include v h f

theorem normal_tube : Bdd (dom n) (fun a : ι × ℕ => w a.1 * rate a.2)
    fun a => ⇑(dil (scale a.2) (normal T (V a.1) (F a.1) a.2) - thom (F a.1) - residue T (V a.1) (F a.1)) := by
  have d := (Maps.out (drift_maps (T := T)) Prod.snd (F := fun a : ι × ℕ => F a.1) (h.reindex Prod.fst)).1
  have p := (Bdd.dil_sub (W := fun a : ι × ℕ => V a.1 - thom (F a.1)) ((v.sub (h.op (thom_mem IsForm.diffOps))).reindex Prod.fst)
    fun a => Set.Ioc_subset_Icc_self (scale_mem a.2)).index (w' := fun a => w a.1 * rate a.2) id 1 fun a => by
      simp only [id, abs_mul, abs_one, one_mul, mul_comm |w _|]; gcongr
      exacts [(scale_pos _).le, pow_le_pow_left₀ (by norm_num) (by norm_num) _]
  have q := ((Bdd.dil_sub (d.reindex (Prod.fst (β := ℕ))) fun a => Set.Ioc_subset_Icc_self (scale_mem a.2)).finsum
    (fun a : ι × ℕ => range a.2) fun a k => ((a.1, k), a.2 - k)).index (w' := fun a => w a.1 * rate a.2) id 2 fun a => by
      have this (M) : ∑ k ∈ range M, scale (M - k) * rate k ≤ 2 * rate M := by
        induction M with
        | zero => simp [rate]
        | succ M i =>
          rw [sum_range_succ, sum_congr rfl (g := fun k => 2⁻¹ * (scale (M - k) * rate k)) fun k m => by
            rw [Nat.sub_add_comm (mem_range.1 m).le, ← scale_succ (M - k)]; ring, ← mul_sum, rate_add, Nat.add_sub_cancel_left]
          norm_num [scale.eq_1 1, rate.eq_1 1]; linarith
      simp only [id, abs_mul, abs_of_pos (scale_pos _), abs_of_pos (rate_pos _), mul_left_comm _ |w _|, ← mul_sum, abs_two]
      rw [abs_abs, abs_of_nonneg (sum_nonneg fun _ _ => (mul_pos (scale_pos _) (rate_pos _)).le)]
      gcongr; exact this _
  have r := ((d.dil 0).index (w' := fun a : (ι × ℕ) × ℕ => w a.1.1 * rate a.1.2 * rate a.2) (fun a => (a.1.1, a.2 + a.1.2)) 1
    fun a => by simp only [rate_add, abs_one, one_mul]; exact (congrArg abs (by ring)).le).tsum (w := fun a : ι × ℕ => w a.1 * rate a.2) summable_rate
  refine ((p.add q).sub r).congr fun a x hx => ?_
  have s := (sums_drift (T := T) (F a.1)).sum x hx
  have e : ∀ k ∈ range a.2, dil (scale (a.2 - k) * scale k) (drift T k (F a.1)) x = dil (scale a.2) (drift T k (F a.1)) x :=
    fun k m => by rw [scale, scale, pow_sub_mul_pow _ (mem_range.1 m).le]; rfl
  simp only [id, (f _).normal_eq, residue, map_add, map_sum, Forms.sub_apply, Forms.add_apply, Forms.sum_apply, ← s.tsum_eq, dil_dil, zero_mul,
    ← s.summable.sum_add_tsum_nat_add a.2, sum_sub_distrib, sum_congr rfl e, thomAt, Module.End.mul_apply, mul_inv_cancel₀ (scale_ne _), dil_one]
  abel

theorem residue_bdd : Bdd (dom n) w fun i => residue T (V i) (F i) :=
  ((v.sub (h.op (thom_mem IsForm.diffOps))).sub ((normal_tube (T := T) v h f).index (·, 0) 1 (by simp [rate]))).congr
    fun i x _ => by simp [normal, greenForm]

theorem normal_bdd : Bdd (dom n) (fun a : ι × ℕ => w a.1) fun a => dil (scale a.2) (normal T (V a.1) (F a.1) a.2) :=
  ((((h.op (thom_mem IsForm.diffOps)).add (residue_bdd (T := T) v h f)).reindex Prod.fst).add ((normal_tube (T := T) v h f).index id 1 fun a => by
    simpa [abs_of_pos (rate_pos _)] using mul_le_of_le_one_right (abs_nonneg (w a.1))
      (show rate a.2 ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)))).congr fun i x _ => by simp

end

theorem value_normal {V F : Forms n} (f : IsFlat F) (W : Wide T F) (M) (hx : x ∈ dom n) (v : V - source F ∈ ideal n (detAt x) 0)
    (y : yAt x = 0) (l : T + 1 < rho x) : value x (dil (scale M) (normal T V F M)) = 0 := by
  have r := rho_zoom (scale_pos M).le x
  have y' : yAt (zoom (scale M) x) = 0 := by simp [y]
  have t (k) : onGraph (detAt x) (trimmed T k F) = onGraph (detAt x) (remainder k F) := (Submodule.Quotient.eq _).2 <| by
    rw [← dil_cancel (scale_ne k) (_ - _)]
    refine dil_mem (by simp) (mem_of_vanishes hx.2 fun x hx _ y => ?_)
    rcases le_or_gt (rho x) T with l | l
    · simp [dil_trimmed, cut_one l]
    · simp [dil_trimmed, W.2 k x hx (by simpa [y])]
  have : value (zoom (scale M) x) (normal T V F M) = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
      (f.green_limit (x := zoom (scale M) x) hx y' (r ▸ mul_pos (scale_pos M) (by linarith [W.1])))
    filter_upwards [eventually_ge_atTop M] with N g
    rw [value_eq, ← normal_stable W.1 V F (g.trans N.le_succ) (x := zoom _ x) hx (by rw [r]; nlinarith [scale_pos M]), ← value_eq]
    simp only [normal, greenForm, LinearMap.sum_apply, LinearMap.add_apply, map_add, map_sum, onGraph_value y' ((Submodule.Quotient.eq _).2 v),
      onGraph_value y' (onGraph_op d₁_ideal (onGraph_op d₂_ideal (t _)))]
  have e := dil_apply (scale M) x (wedgeDy false (wedgeDy true (normal T V F M)))
  rw [← value_apply, this, dY_mem_homog_one _ _ (scale_ne M), dY_mem_homog_one _ _ (scale_ne M)] at e
  simp only [map_smul, Forms.smul_apply] at e
  simpa [value_apply] using e

theorem IsFlat.residue_eq {V F : Forms n} (f : IsFlat F) (W : Wide T F) (two : 2 ≤ n) (hx : x ∈ dom n) (v : V - source F ∈ ideal n (detAt x) 0) :
    residue T V F x = 0 := by
  have b (V : Forms n) : Bdd (dom n) 1 fun _ : Unit => V := .const isOpen_dom V.smooth
  obtain ⟨a, y, l⟩ := exists_far two hx (T + 1)
  have m : (x.1, x.2.1, a) ∈ dom n := hx
  obtain ⟨D, -, d⟩ := ((normal_tube (T := T) (b V) (b F) fun _ => f).op discardDyTerms_diffOps).le m
  have z {W : Forms n} (h : value (x.1, x.2.1, a) W = 0) : discardDyTerms W (x.1, x.2.1, a) = 0 := iY_eq_zero_of_eq_zero _ (iY_eq_zero_of_eq_zero _ h)
  have e : discardDyTerms (residue T V F) (x.1, x.2.1, a) = residue T V F x := by
    rw [← dil_residue (T := T) V F 0, discardDyTerms_dil_zero]; simp [dil_apply, zoom_apply]
  refine norm_le_zero_iff.1 (ge_of_tendsto' (mul_zero D ▸ summable_rate.tendsto_atTop_zero.const_mul D) fun M => ?_)
  simpa [z (value_normal f W M m v y l), z (value_thom m y (by linarith [W.1]) F), e, abs_of_pos (rate_pos _)] using d ((), M)

theorem normal_near (two : 2 ≤ n) {V F : ι → Forms n} {b : ι → ℂ} {L} (v : Bdd (dom n) w fun i => V i) (h : Bdd (dom n) w fun i => F i)
    (f : ∀ i, IsFlat (F i)) (l : IsCompact L) (z : ∀ b ∈ L, b ≠ 0) (m : ∀ i, b i ∈ L) (g : ∀ i, V i - source (F i) ∈ ideal n (b i) 0)
    (W : ∀ i, Wide T (F i)) : ∀ K ⊆ dom n, IsCompact K → ∃ C, ∀ i M, ∀ x ∈ K,
      ‖dil (scale M) (normal T (V i) (F i) M) x - thom (F i) x‖ ≤ C * |w i| * (‖detAt x - b i‖ + rate M) ∧
      (T + 1 < rho (Capelli.retract (b i) x) → ‖discardDyTerms (dil (scale M) (normal T (V i) (F i) M)) x‖ ≤ C * |w i| * (‖detAt x - b i‖ + ‖yAt x‖)) := by
  intro K s c
  obtain ⟨A, a0, a⟩ := (normal_tube (T := T) v h f).base.le K c s
  obtain ⟨B, r0, r⟩ := (residue_bdd (T := T) v h f).retract (c.image (zoom 0).continuous) (by rintro _ ⟨x, k, rfl⟩; exact (zoom_mem ..).2 (s k)) l z
  obtain ⟨C, d0, d⟩ := ((normal_bdd (T := T) v h f).op discardDyTerms_diffOps).retract c s l z
  refine ⟨max (max A B) C, fun i M x hx => ⟨?_, fun u => ?_⟩⟩
  · have o : zoom 0 x ∈ dom n := (zoom_mem ..).2 (s hx)
    have r := r i _ (m i) _ ⟨x, hx, rfl⟩
    have a := a (i, M) x hx
    rw [(f i).residue_eq (W i) two (Capelli.retract_mem o (z _ (m i))) (by rw [Capelli.detAt_retract o]; exact g i),
      show residue T (V i) (F i) (zoom 0 x) = residue T (V i) (F i) x by rw [← dil_residue (T := T) _ _ 0]; simp [dil_apply, zoom_apply]] at r
    simp only [sub_zero, detAt_zoom, yAt_zoom, Complex.ofReal_zero, zero_mul, norm_zero, add_zero, abs_mul, abs_of_pos (rate_pos _),
      Forms.sub_apply, ← mul_assoc] at a r
    have := (rate_pos M).le
    grw [norm_le_norm_add_norm_sub' _ (residue T (V i) (F i) x), a, r, mul_add]
    gcongr <;> simp
  · have d := d (i, M) _ (m i) x hx
    rw [show discardDyTerms _ (Capelli.retract (b i) x) = 0 from iY_eq_zero_of_eq_zero _ (iY_eq_zero_of_eq_zero _ (value_normal (f i) (W i) M (Capelli.retract_mem (s hx) (z _ (m i)))
      (by rw [Capelli.detAt_retract (s hx)]; exact g i) (Capelli.yAt_retract (s hx) (z _ (m i))) u)), sub_zero] at d
    exact d.trans (by gcongr; simp)

end FormsAsCovers.Infinity.Thom
