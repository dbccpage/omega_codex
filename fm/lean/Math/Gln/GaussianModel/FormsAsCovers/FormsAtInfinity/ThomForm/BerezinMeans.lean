import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.TopDegreeForms
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.FiniteOrderFamilies
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton MeasureTheory Metric Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace

variable {m : ℕ} {x : Point (m + 2)}

abbrev Euc (m : ℕ) := EuclideanSpace ℂ (Fin (m + 2))

def unitBallMeasure (m : ℕ) : Measure (Euc m) := volume.restrict (ball 0 1)

instance : IsFiniteMeasure (unitBallMeasure m) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

open Classical in
def unitDirection (v : Euc m) : Euc m := if v = 0 then .single 0 1 else (‖v‖ : ℂ)⁻¹ • v

@[simp] theorem norm_unitDirection (v : Euc m) : ‖unitDirection v‖ = 1 := by unfold unitDirection; split_ifs with h <;> simp [norm_smul, h]
theorem measurable_unitDirection : Measurable (unitDirection (m := m)) := .ite measurableSet_eq measurable_const (by fun_prop)

theorem integrable_unitDirection {E : Type} [NormedAddCommGroup E] {F : Euc m → E} (c : Continuous F) : Integrable (fun v => F (unitDirection v)) (unitBallMeasure m) :=
  ((isCompact_sphere (0 : Euc m) 1).exists_bound_of_continuousOn c.continuousOn).elim fun C l =>
    .of_bound (c.comp_aestronglyMeasurable measurable_unitDirection.aestronglyMeasurable) C (.of_forall fun _ => l _ (by simp))

def sphereK (G : Euc m → ℂ) (c : Continuous G) : Kernel (m + 2) (Euc m) :=
  ⟨unitBallMeasure m, fun v => G (unitDirection v), fun v a => unitDirection v (a.elim id id), inferInstance, integrable_unitDirection c,
    by have := measurable_unitDirection (m := m); fun_prop, 1, fun v _ => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => (PiLp.norm_apply_le _ _).trans (norm_unitDirection v).le⟩

def mirror (w v : Euc m) : Euc m := (2 * ⟪w, v⟫_ℂ / ⟪w, w⟫_ℂ) • w - v

theorem mirror_spec {a b : Euc m} {r : ℝ} (p : ‖a‖ = 1) (q : ‖b‖ = 1) (h : ⟪a, b⟫_ℂ = r) (l : 0 ≤ r) :
    ⟪a + b, a + b⟫_ℂ ≠ 0 ∧ (∀ v, ‖mirror (a + b) v‖ = ‖v‖) ∧ ∀ F : ℝ → Euc m → ℂ,
      ∫ v, F ‖⟪unitDirection v, b⟫_ℂ‖ (unitDirection v) ∂unitBallMeasure m = ∫ v, F ‖⟪unitDirection v, a⟫_ℂ‖ (mirror (a + b) (unitDirection v)) ∂unitBallMeasure m := by
  have h' : ⟪b, a⟫_ℂ = r := by rw [← inner_conj_symm, h]; simp
  have u : 2 * ⟪a + b, a⟫_ℂ = ⟪a + b, a + b⟫_ℂ := by simp only [inner_add_left, inner_add_right, h, h']; simp [p, q]; ring
  have z : ⟪a + b, a + b⟫_ℂ ≠ 0 := by rw [← u, inner_add_left, h']; simp [p]; norm_cast; linarith
  obtain ⟨R, e⟩ : ∃ R : Euc m ≃ₗᵢ[ℂ] Euc m, mirror (a + b) = R := ⟨(ℂ ∙ (a + b)).reflection, funext fun v => by
    rw [Submodule.reflection_singleton_apply, mirror, inner_self_eq_norm_sq_to_K]; module⟩
  have k : R a = b := by rw [← e, mirror, u, div_self z]; simp
  refine ⟨z, by simp [e], fun F => ?_⟩
  let S : Euc m ≃ₗᵢ[ℝ] Euc m := ⟨R.toLinearEquiv.restrictScalars ℝ, R.norm_map⟩
  rw [unitBallMeasure, ← S.measurePreserving.setIntegral_preimage_emb S.toHomeomorph.measurableEmbedding, S.preimage_ball, map_zero, e]
  refine integral_congr_ae (ae_restrict_of_ae ((Measure.ae_ne _ 0).mono fun v z => ?_))
  have : unitDirection (S v) = R (unitDirection v) := by change unitDirection (R v) = _; simp [unitDirection, z]
  simp only [this, ← k, R.inner_map_map]

def moment (m d : ℕ) : ℝ := ∫ v, (‖⟪unitDirection v, unitDirection 0⟫_ℂ‖ ^ 2) ^ d ∂unitBallMeasure m

theorem moment_eq {b : Euc m} (q : ‖b‖ = 1) (d) : ∫ v, (‖⟪unitDirection v, b⟫_ℂ‖ ^ 2) ^ d ∂unitBallMeasure m = moment m d := by
  obtain ⟨c, u, e⟩ := Complex.exists_norm_eq_mul_self ⟪unitDirection 0, b⟫_ℂ
  have := (mirror_spec (b := c • b) (norm_unitDirection 0) (by simp [norm_smul, u, q]) ((inner_smul_right ..).trans e.symm) (norm_nonneg _)).2.2
    fun t _ => ((t ^ 2) ^ d : ℝ)
  simpa only [inner_smul_right, norm_mul, u, one_mul, integral_complex_ofReal, Complex.ofReal_inj, moment] using this

def pOf (x : Point (m + 2)) : Euc m := .toLp 2 x.2.1

theorem pOf_ne (hx : x ∈ dom _) : pOf x ≠ 0 := by simpa [pOf] using hx.1

theorem zonal_eq (hx : x ∈ dom _) (a : Euc m) : zonal (star a.ofLp) x = (‖⟪a, unitDirection (pOf x)⟫_ℂ‖ ^ 2 : ℝ) := by
  have : linearCoef (star a.ofLp) x = ⟪a, pOf x⟫_ℂ := by rw [linearCoef_apply, dotProduct_comm]; rfl
  simp [zonal, this, Complex.mul_conj', unitDirection, pOf_ne hx, inner_smul_right, len_eq, ← pOf.eq_1, -inner_conj_symm]; ring

variable (φ : Coef (m + 2))

def swapped (z : Point (m + 2) × Euc m) : ℂ := Real.smoothTransition (2 * ‖z.2‖ ^ 2 - 1) • φ (z.1.1, z.2.ofLp, 0)

theorem swapped_eq {a : Euc m} (h : ‖a‖ = 1) : swapped φ (x, a) = φ (x.1, a.ofLp, 0) := by norm_num [swapped, h]

theorem smooth_swapped {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Z → Point (m + 2) × Euc m} {z} (h : (f z).1 ∈ dom _)
    (s : ContDiffAt ℝ ∞ f z := by fun_prop) : ContDiffAt ℝ ∞ (fun z => swapped φ (f z)) z := by
  refine ContDiffAt.comp (g := swapped φ) z ?_ s
  generalize f z = z at h
  have c : ContDiff ℝ ∞ fun z : Point (m + 2) × Euc m => 2 * ‖z.2‖ ^ 2 - 1 := (contDiff_const.mul (contDiff_snd.norm_sq ℂ)).sub contDiff_const
  by_cases e : z.2 = 0
  · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq (((c.continuous.tendsto z).eventually_le_const (u := 0) (by simp [e])).mono
      fun y l => by simp [swapped, Real.smoothTransition.zero_of_nonpos l])
  · exact (Real.smoothTransition.contDiff.comp c).contDiffAt.smul (ContDiffAt.comp (g := φ) (f := fun z : Point (m + 2) × Euc m => (z.1.1, z.2.ofLp, 0))
      z (φ.smooth _ ⟨by simpa using e, h.2⟩) (by fun_prop))

def halfOf (u : Flat (m + 2)) : Euc m := .toLp 2 fun i => u (.inl i)

@[fun_prop] theorem contDiff_halfOf : ContDiff ℝ ∞ (halfOf (m := m)) := by unfold halfOf; fun_prop

theorem smooth_term (d : ℕ) (z : Point (m + 2) × Flat (m + 2)) (h : z.1 ∈ dom _) :
    ContDiffAt ℝ ∞ (fun z : Point (m + 2) × Flat (m + 2) => swapped φ (z.1, halfOf z.2) * zonal (star (halfOf z.2).ofLp) z.1 ^ d) z := by
  refine (smooth_swapped φ (f := fun z : Point (m + 2) × Flat (m + 2) => (z.1, halfOf z.2)) h).mul (.pow ?_ d)
  have r := ((reciprocalLengthCoef ^ 2 : Coef (m + 2)).smooth _ h).comp z contDiffAt_fst
  have c : ContDiff ℝ ∞ fun z : ℂ => conj z := contDiff_tw true
  have l : ContDiff ℝ ∞ fun z : Point (m + 2) × Flat (m + 2) => linearCoef (star (halfOf z.2).ofLp) z.1 := by simp [linearCoef_apply, dotProduct, halfOf]; fun_prop
  exact (l.mul (c.comp l)).contDiffAt.mul r

def mean (d : ℕ) : Coef (m + 2) := .of (fun x => ∫ v, φ (x.1, (unitDirection v).ofLp, 0) * zonal (star (unitDirection v).ofLp) x ^ d ∂unitBallMeasure m) <|
  Smooth.congr (fun _ hx => (sphereK 1 continuous_const).contDiffAt_integral isOpen_dom (smooth_term φ d) hx)
    fun x _ => by simp [sphereK, halfOf, swapped_eq]

theorem mean_apply (d) : mean φ d x = ∫ v, φ (x.1, (unitDirection v).ofLp, 0) * zonal (star (unitDirection v).ofLp) x ^ d ∂unitBallMeasure m := rfl

theorem continuous_swapped (hx : x ∈ dom _) : Continuous fun a => swapped φ (x, a) :=
  continuous_iff_continuousAt.2 fun _ => (smooth_swapped φ (f := fun a => (x, a)) hx).continuousAt

theorem integrable_mean (hx : x ∈ dom _) (d : ℕ) : Integrable (fun v => φ (x.1, (unitDirection v).ofLp, 0) * zonal (star (unitDirection v).ofLp) x ^ d) (unitBallMeasure m) := by
  have := continuous_swapped φ hx
  simpa only [swapped_eq φ (norm_unitDirection _)] using integrable_unitDirection (F := fun a => swapped φ (x, a) * zonal (star a.ofLp) x ^ d)
    (by simp only [zonal_eq hx]; exact this.mul (by fun_prop))

theorem del_label {n} {h : Coef n} (c : ∀ x y : Point n, x.1 = y.1 → h x = h y) (e W) : del e (mul h W) = mul h (del e W) :=
  sub_eq_zero.1 (show dm e h W = 0 from Forms.ext fun x hx => by
    have z (a) := wirtinger_of_affine_on_line (v := dir a) (u := 0) (h.smooth.diff hx) (fun _ => by simpa using c _ x (by cases a <;> simp [dir])) e
    simp [dm_eq_sum, Coef.der_apply, z])

theorem del_del_mean_mul_etaPow (hx : x ∈ dom _) (d : ℕ) : (m + 1 : ℂ) • del false (del true (mul (mean φ (d + 1)) (etaPow _ m))) x =
    ((d + 1) * ((d + 1) * mean φ d x - (d + m + 2) * mean φ (d + 1) x)) • etaPow _ (m + 1) x := by
  let L (u : Euc m) : Coef (m + 2) := .of (fun x => swapped φ (x, u)) fun _ hx => smooth_swapped φ (f := fun x => (x, u)) hx
  have l (u x) : L u x = swapped φ (x, u) := rfl
  have s : SmoothFam fun u => mul (L (halfOf u)) (mul (zonal (star (halfOf u).ofLp) ^ (d + 1)) (etaPow _ m)) := fun z h => by
    simp only [mul_apply, smul_smul, Coef.pow_apply]
    exact (smooth_term φ _ z h).smul (((etaPow _ m).smooth _ h).comp z contDiffAt_fst)
  have p (v) : halfOf ((sphereK 1 continuous_const).pos v) = unitDirection (m := m) v := rfl
  have := s.op_integral (ops_le (mul_mem (del_mem false) (del_mem true))) (sphereK 1 continuous_const) (W := mul (mean φ (d + 1)) (etaPow _ m))
    (fun x _ => by simp only [p, mul_apply, smul_smul, integral_smul_const, l, Coef.pow_apply]; simp [sphereK, swapped_eq, mean_apply]) x hx
  have o (v : Euc m) : star (unitDirection v).ofLp ⬝ᵥ star (star (unitDirection v).ofLp) = 1 := by
    rw [star_star, dotProduct_comm]; exact (show ⟪unitDirection v, unitDirection v⟫_ℂ = 1 by simp)
  have c (u) := del_label (h := L u) fun x y e => by simp [l, swapped, e]
  simp only [Module.End.mul_apply, p, c] at this
  rw [this, ← integral_smul, mean_apply, mean_apply, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((integrable_mean φ hx _).const_mul _) ((integrable_mean φ hx _).const_mul _), ← integral_const_mul, ← integral_smul_const]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [sphereK, Pi.one_apply, one_smul, mul_apply, l, swapped_eq φ (norm_unitDirection v)]
  linear_combination (norm := module) φ (x.1, (unitDirection v).ofLp, 0) • ddc_zonal_pow hx (o v) d

theorem mean_one (hx : x ∈ dom _) (d) : mean 1 d x = moment m d := by
  simp only [mean_apply, zonal_eq hx, Coef.one_apply, one_mul, ← Complex.ofReal_pow, integral_complex_ofReal, moment_eq (norm_unitDirection _)]

theorem moment_succ (m d : ℕ) : (d + m + 2) * moment m (d + 1) = (d + 1) * moment m d := by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ dom (m + 2) := ⟨(Matrix.of.symm 1, 1, 0), one_ne_zero, by simp [detAt]⟩
  have := del_del_mean_mul_etaPow 1 hx d
  rw [mul_congr (k := algebraMap ℂ _ (moment m (d + 1))) fun _ h => mean_one h _, mean_one hx, mean_one hx] at this
  replace := this.symm
  simp [del_etaPow, etaPow_ne hx (k := m + 1), Nat.cast_add_one_ne_zero, sub_eq_zero] at this
  exact_mod_cast this.symm

theorem moment_pos (m d) : 0 < moment m d := by
  induction d with
  | zero => simpa [moment, unitBallMeasure] using! ENNReal.toReal_pos (measure_ball_pos volume (0 : Euc m) one_pos).ne' measure_ball_lt_top.ne
  | succ d i => exact pos_of_mul_pos_right (a := (d + m + 2 : ℝ)) (by rw [moment_succ]; positivity) (by positivity)

def berezinMean (d : ℕ) : Coef (m + 2) := (moment m d : ℂ)⁻¹ • mean φ d

theorem BoundedUpToOrder.berezinMean {ι : Type} {w k} {φ : ι → Coef (m + 2)} (h : BoundedUpToOrder (dom _) w k fun i => φ i) :
    BoundedUpToOrder (dom _) (fun a : ι × ℕ => w a.1) k fun a => berezinMean (φ a.1) a.2 := by
  refine .of_local isOpen_dom fun x₀ h₀ => ?_
  obtain ⟨a, u, z⟩ : ∃ a, ‖a‖ = 1 ∧ ⟪pOf x₀, a⟫_ℂ ≠ 0 := ⟨_, norm_unitDirection (pOf x₀), by simp [unitDirection, pOf_ne h₀, inner_smul_right]⟩
  have sp : ContDiff ℝ ∞ (pOf (m := m)) := by unfold pOf; fun_prop
  have si := sp.inner ℂ (contDiff_const (c := a))
  let V := dom _ ∩ {x | ⟪pOf x, a⟫_ℂ ≠ 0}
  have o : IsOpen V := isOpen_dom.inter (isOpen_ne.preimage si.continuous)
  let b (x) := (‖⟪pOf x, a⟫_ℂ • pOf x‖⁻¹ : ℝ) • ⟪pOf x, a⟫_ℂ • pOf x
  have ne {x} (hx : x ∈ V) := smul_ne_zero hx.2 (pOf_ne hx.1)
  have spec {x} (hx : x ∈ V) := mirror_spec (b := b x) (r := ‖⟪pOf x, a⟫_ℂ • pOf x‖⁻¹ * ‖⟪pOf x, a⟫_ℂ‖ ^ 2) u
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (ne hx))])
    (by simp only [b, ← Complex.coe_smul, inner_smul_right]; rw [← inner_conj_symm a, Complex.mul_conj']; simp) (by positivity)
  have sm (z : Point (m + 2) × Euc m) (hz : z.1 ∈ V) : ContDiffAt ℝ ∞ (fun z : Point (m + 2) × Euc m => mirror (a + b z.1) z.2) z := by
    have t := (si.fun_smul sp).contDiffAt (x := z.1)
    have s : ContDiffAt ℝ ∞ (fun z : Point (m + 2) × Euc m => a + b z.1) z :=
      contDiffAt_const.add (ContDiffAt.comp (g := b) z (((t.norm ℂ (ne hz)).inv (norm_ne_zero_iff.2 (ne hz))).smul t) contDiffAt_fst)
    simp only [mirror, div_eq_mul_inv]
    exact (((contDiffAt_const.mul (s.inner ℂ contDiffAt_snd)).mul ((s.inner ℂ s).inv (spec hz).1)).fun_smul s).sub contDiffAt_snd
  let Φ (z : Euc m × Point (m + 2)) : Point (m + 2) := (z.2.1, (mirror (a + b z.2) z.1).ofLp, 0)
  have sΦ (z) (hz : z ∈ Set.univ ×ˢ V) : ContDiffAt ℝ ∞ Φ z := by
    have : ContDiffAt ℝ ∞ (fun z : Euc m × Point (m + 2) => mirror (a + b z.2) z.1) z := (sm z.swap hz.2).comp z (contDiffAt_snd.prodMk contDiffAt_fst)
    exact contDiffAt_snd.fst.prodMk ((PiLp.contDiff_ofLp.contDiffAt.comp z this).prodMk contDiffAt_const)
  have B := (h.reindex fun a : (ι × ℕ) × Euc m => a.1.1).comp ((Bdd.const (isOpen_univ.prod o) sΦ).slice o (isCompact_sphere 0 1)
    (Set.subset_univ _) (t := fun a : (ι × ℕ) × Euc m => unitDirection a.2) (by simp) k) fun K c s =>
      ⟨Φ '' (sphere 0 1 ×ˢ K), ((isCompact_sphere 0 1).prod c).image_of_continuousOn fun z m => (sΦ z ⟨trivial, s m.2⟩).continuousAt.continuousWithinAt, by
        rintro _ ⟨z, m, rfl⟩
        exact ⟨by simpa [Φ] using norm_ne_zero_iff.1 (((spec (s m.2)).2.1 z.1).trans_ne (by simp [mem_sphere_zero_iff_norm.1 m.1])), (s m.2).1.2⟩,
        fun _ _ m => ⟨_, ⟨by simp, m⟩, rfl⟩⟩
  refine ⟨V, ⟨h₀, z⟩, (BoundedUpToOrder.kernels (U := V) (w := fun a : ι × ℕ => w a.1)
    (fun i => sphereK (fun v => ((‖⟪v, a⟫_ℂ‖ ^ 2) ^ i.2 / moment m i.2 : ℝ)) (by fun_prop)) (fun i => ?_)
    (F := fun i z => swapped (φ i.1) (z.1, mirror (a + b z.1) (halfOf z.2))) (fun i z hz => ?_)
    (B.congr fun i x hx => swapped_eq _ (((spec hx).2.1 _).trans (norm_unitDirection i.2)))).congr fun i x hx => ?_⟩
  · simp [sphereK, integral_div, moment_eq u, abs_of_pos (moment_pos m i.2), div_self_le_one]
  · exact smooth_swapped _ (f := fun z : Point (m + 2) × Flat (m + 2) => (z.1, mirror (a + b z.1) (halfOf z.2))) hz.1
      (contDiffAt_fst.prodMk ((sm (z.1, halfOf z.2) hz).comp (f := fun z : Point (m + 2) × Flat (m + 2) => (z.1, halfOf z.2)) z (by fun_prop)))
  have e (v : Euc m) : ‖⟪v, unitDirection (pOf x)⟫_ℂ‖ = ‖⟪v, b x⟫_ℂ‖ := by
    have := norm_ne_zero_iff.2 hx.2
    simp [b, ← Complex.coe_smul, unitDirection, pOf_ne hx.1, inner_smul_right, norm_smul]; field_simp
  have := (spec hx).2.2 fun t v => (moment m i.2 : ℂ)⁻¹ * (φ i.1 (x.1, v.ofLp, 0) * ((t ^ 2 : ℝ) : ℂ) ^ i.2)
  simp only [Thom.berezinMean, Coef.smul_apply, smul_eq_mul, mean_apply, ← integral_const_mul, zonal_eq hx.1, e, this]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp [sphereK, halfOf, swapped_eq _ (((spec hx).2.1 _).trans (norm_unitDirection v))]; ring

theorem tendsto_berezinMean (hx : x ∈ dom _) (h : ∀ c : ℂ, c ≠ 0 → φ (x.1, c • x.2.1, 0) = φ x) : Tendsto (berezinMean φ · x) atTop (𝓝 (φ x)) := by
  obtain ⟨s, hs⟩ : ∃ s : Euc m → ℝ, s = fun a => ‖⟪a, unitDirection (pOf x)⟫_ℂ‖ ^ 2 := ⟨_, rfl⟩
  have cs : Continuous s := by subst hs; fun_prop
  have cφ := ((continuous_swapped φ hx).fun_sub (continuous_const (y := φ x))).norm
  have le {a : Euc m} (u : ‖a‖ = 1) : s a ≤ 1 := hs ▸ pow_le_one₀ (norm_nonneg _) ((norm_inner_le_norm ..).trans (by simp [u]))
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  have lt (a) (k : a ∈ sphere 0 1 ∩ {a | ε / 2 ≤ ‖swapped φ (x, a) - φ x‖}) : 0 < 1 - s a := by
    have u := mem_sphere_zero_iff_norm.1 k.1
    refine sub_pos.2 ((le u).lt_of_ne fun z => (half_pos e).not_ge (le_of_le_of_eq k.2 ?_))
    obtain ⟨c, c0, q⟩ := (norm_inner_eq_norm_iff (𝕜 := ℂ) (x := unitDirection (pOf x)) (y := a) (norm_ne_zero_iff.1 (by simp)) (norm_ne_zero_iff.1 (by simp [u]))).1
      (by rw [hs, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_inner_symm] at z; simpa [u])
    rw [swapped_eq φ u, ← h (c * (‖pOf x‖ : ℂ)⁻¹) (by simp [c0, pOf_ne hx]), q]; simp only [unitDirection, pOf_ne hx, ite_false, smul_smul]; simp [pOf]
  obtain ⟨C, l⟩ := ((isCompact_sphere (0 : Euc m) 1).inter_right (isClosed_le continuous_const cφ)).bddAbove_image
    (cφ.continuousOn.div (continuous_const.sub cs).continuousOn fun a k => (lt a k).ne')
  replace l (v) : ‖φ (x.1, (unitDirection v).ofLp, 0) - φ x‖ ≤ ε / 2 + |C| * (1 - s (unitDirection v)) := by
    have := mul_nonneg (abs_nonneg C) (sub_nonneg.2 (le (norm_unitDirection v)))
    rw [← swapped_eq φ (norm_unitDirection v)]
    rcases le_total ‖swapped φ (x, unitDirection v) - φ x‖ (ε / 2) with g | g; · linarith
    have k : unitDirection v ∈ sphere 0 1 ∩ {a | ε / 2 ≤ ‖swapped φ (x, a) - φ x‖} := ⟨by simp, g⟩
    linarith [(div_le_iff₀ (lt _ k)).1 ((l ⟨_, k, rfl⟩).trans (le_abs_self C))]
  filter_upwards [((tendsto_const_nhds (x := |C| * (m + 1))).div_atTop (tendsto_atTop_add_const_right _ (m + 2 : ℝ)
    tendsto_natCast_atTop_atTop)).eventually_lt_const (half_pos e)] with d small
  have p := moment_pos m d
  have i (d : ℕ) := integrable_unitDirection (F := fun a => s a ^ d) (cs.pow d)
  have j (d) : ∫ v, s (unitDirection v) ^ d ∂unitBallMeasure m = moment m d := hs ▸ moment_eq (norm_unitDirection _) d
  have : ‖mean φ d x - φ x * mean 1 d x‖ ≤ (ε / 2 + |C|) * moment m d - |C| * moment m (d + 1) := by
    rw [mean_apply, mean_apply, ← j, ← j, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (integrable_mean φ hx d) ((integrable_mean 1 hx d).const_mul _), ← integral_sub ((i _).const_mul _) ((i _).const_mul _)]
    refine norm_integral_le_of_norm_le (((i _).const_mul _).sub ((i _).const_mul _)) (.of_forall fun v => ?_)
    rw [Coef.one_apply, one_mul, ← sub_mul, norm_mul, norm_pow, show ‖zonal _ x‖ = s (unitDirection v) by simp [zonal_eq hx, hs]]
    exact (mul_le_mul_of_nonneg_right (l v) (by subst hs; positivity)).trans_eq (by ring)
  rw [dist_eq_norm, show berezinMean φ d x - φ x = (mean φ d x - φ x * mean 1 d x) / moment m d by
    have := Complex.ofReal_ne_zero.2 p.ne'; simp [berezinMean, mean_one hx]; field_simp, norm_div, Complex.norm_real, Real.norm_of_nonneg p.le]
  grw [this, eq_div_of_mul_eq (by positivity) ((mul_comm _ _).trans (moment_succ m d))]
  exact lt_of_eq_of_lt (b := ε / 2 + |C| * (m + 1) / (d + (m + 2))) (by field_simp; ring) (by linarith)

end FormsAsCovers.Infinity.Thom
