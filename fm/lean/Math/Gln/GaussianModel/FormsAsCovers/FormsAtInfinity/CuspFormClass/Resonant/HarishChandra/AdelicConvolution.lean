import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.HarishChandra.DerivativeDecomposition

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Infinity.True.ResonantSeries

open NumberField MeasureTheory Filter Topology GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change
open Spectrum (archGL principal)
open Grand.Cusp (height height_pos IsCusp)
open Newton (invertibles times)
open Capelli (Mat mat isOpen_det)
open scoped Classical ComplexConjugate

noncomputable section

variable {n N : ℕ} {E : Type} [Field E] [NumberField E] (ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedEmbedding.mixedSpace E)) {b β : Mat n → ℂ} {m x : Mat n} {u : GA n E → ℂ}

def toGL (m : Mat n) : GL (Fin n) ℂ := if h : m ∈ invertibles n then .mkOfDetNeZero (.of m) h else 1

theorem mat_mem (g : GL (Fin n) ℂ) : mat g ∈ invertibles n := g.det_ne_zero

theorem mat_toGL (h : m ∈ invertibles n) : mat (toGL m) = m := by rw [toGL, dite_eq_left h]; rfl

theorem toGL_mat (g : GL (Fin n) ℂ) : toGL (mat g) = g := Units.ext (mat_toGL (mat_mem g))

def lift (m : Mat n) : GA n E := archGL (ι (toGL m))

theorem lift_times (a : m ∈ invertibles n) (b : x ∈ invertibles n) : lift ι (times m x) = lift ι m * lift ι x := by
  simp only [lift, ← map_mul]; congr 2
  exact Units.ext ((mat_toGL (times_mem a b)).trans (congrArg₂ times (mat_toGL a) (mat_toGL b)).symm)

theorem continuousOn_lift : ContinuousOn (lift ι) (invertibles n) := (Spectrum.continuous_archGL.comp (map_continuous ι)).comp_continuousOn
  (Capelli.isInducing_mat.continuousOn_iff.2 (continuousOn_id.congr fun _ => mat_toGL))

@[fun_prop] theorem measurable_lift : Measurable (lift ι) := by
  convert (continuousOn_lift ι).measurable_piecewise (continuousOn_const (c := 1)) isOpen_det.measurableSet
  ext1 m; by_cases h : m ∈ invertibles n <;> simp [h, lift, toGL]

def smear (b : Mat n → ℂ) (u : GA n E → ℂ) (y : GA n E) : ℂ := ∫ m, b m * u (y * (lift ι m)⁻¹)

structure IsCuspFormOfLevel (N : ℕ) (u : GA n E → ℂ) : Prop extends IsCusp u where
  level : ∀ k ∈ principal n N E, ∀ y, u (y * k) = u y

theorem commute_lift {k} (h : k ∈ principal n N E) (m) : Commute k (lift ι m)⁻¹ := (Spectrum.commute_archGL (Spectrum.mem_principal.1 h).1 _).symm.inv_right

theorem IsKernel.self {K} (k : IsKernel K b) : Integrable b := k.smooth.continuous.integrable_of_hasCompactSupport k.compact

theorem IsCuspFormOfLevel.smear {K} (h : IsCuspFormOfLevel N u) (k : IsKernel K b) : IsCuspFormOfLevel N (smear ι b u) :=
  ⟨h.integral k.self (measurable_lift ι).inv, fun z m y => by simp only [ResonantSeries.smear, (commute_lift ι m _).right_comm, h.level z m]⟩

theorem IsCuspFormOfLevel.translate (h : IsCuspFormOfLevel N u) (m) : IsCuspFormOfLevel N fun y => u (y * (lift ι m)⁻¹) :=
  ⟨⟨h.continuous.comp (continuous_mul_const _), h.bounded.imp fun _ l _ => l _, by simp [mul_assoc, h.left], fun k a b g => by simpa only [mul_assoc] using h.cuspidal k a b _⟩,
    fun z i y => by simp only [(commute_lift ι i _).right_comm, h.level z i]⟩

def moved (b : Mat n → ℂ) (x m : Mat n) : ℂ := ((Matrix.of x).det * conj (Matrix.of x).det) ^ n * b (times m x)

theorem contDiff_moved (k : IsKernel 1 b) : ContDiff ℝ 1 (moved b).uncurry :=
  have d : ContDiff ℝ 1 fun z : Mat n × Mat n => (Matrix.of z.1).det := (Newton.contDiff_detAt.of_le (by simp)).comp (f := fun z : Mat n × Mat n => (z.1, 0)) (by fun_prop)
  ((d.mul (Complex.conjCLE.contDiff.comp d)).pow n).mul (k.smooth.comp (by fun_prop))

theorem smear_mul {K} (k : IsKernel K b) (h : x ∈ invertibles n) (u y) : smear ι b u (y * lift ι x) = smear ι (moved b x) u y := by
  let L : Mat n →ₗ[ℂ] Mat n := .pi fun i => (Matrix.of x).transpose.toLin' ∘ₗ .proj i
  have e (m) : L m = times m x := by ext; simp [L, times, Matrix.mulVec, dotProduct, mul_comm]
  have bij : Function.Bijective L := Function.bijective_iff_has_inverse.2 ⟨(times · (inv x)), fun _ => by simp [e, times_assoc, times_inv h], fun _ => by simp [e, times_assoc, inv_times h]⟩
  have det : (L.restrictScalars ℝ).toContinuousLinearMap.det = Complex.normSq (Matrix.of x).det ^ n := by
    rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_restrictScalars, LinearMap.det_pi]; simp [Algebra.norm_complex_apply]
  have := integral_image_eq_integral_abs_det_fderiv_smul (f := L) volume .univ (fun _ _ => (L.restrictScalars ℝ).toContinuousLinearMap.hasFDerivWithinAt) bij.1.injOn
    fun m => b m * u (y * lift ι x * (lift ι m)⁻¹)
  rw [Set.image_univ_of_surjective bij.2, Measure.restrict_univ] at this
  refine this.trans (congrArg _ (funext fun m => ?_))
  rw [det, abs_of_nonneg (pow_nonneg (Complex.normSq_nonneg _) _), e, moved]
  by_cases i : m ∈ invertibles n
  · simp [lift_times ι i h, Complex.mul_conj, mul_assoc]
  · simp [k.zero (h := times m x) fun z => i (left_ne_zero_of_mul ((Matrix.det_mul (.of m) (.of x)).symm.trans_ne z))]

def Under (S : Set (Mat n)) (L : ℝ) (β : Mat n → ℂ) : Prop := (∀ m ∈ S, ‖β m‖ ≤ L) ∧ ∀ m ∉ S, β m = 0

theorem exists_under (k : IsKernel 1 b) : ∃ S ⊆ invertibles n, IsCompact S ∧ ∃ L ≥ 0, Under S L b ∧
    ∀ᶠ x in 𝓝 one, x ∈ invertibles n ∧ Under S L (moved b x) ∧ Under S (L * ‖x - one‖) (moved b x - b) := by
  obtain ⟨U, near, sub, compact⟩ := local_compact_nhds (isOpen_det.mem_nhds (one_mem_invertibles (n := n)))
  let S := (fun z : Mat n × Mat n => times z.1 (inv z.2)) '' tsupport b ×ˢ U
  have c : IsCompact S := (k.compact.prod compact).image_of_continuousOn fun z m => (continuous_times.continuousAt.comp
    (continuousAt_fst.prodMk ((smooth_inv (sub m.2)).continuousAt.comp continuousAt_snd))).continuousWithinAt
  have zero {x} (i : x ∈ U) (m) (o : m ∉ S) : moved b x m = 0 :=
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun z => o ⟨(times m x, x), ⟨z, i⟩, by simp [times_assoc, times_inv (sub i)]⟩)
  have self : moved b one = b := by ext; simp [moved, show Matrix.of (one : Mat n) = 1 from rfl]
  obtain ⟨A, le⟩ := (compact.prod c).exists_bound_of_continuousOn (contDiff_moved k).continuous.continuousOn
  obtain ⟨L, lip⟩ := (contDiff_moved k).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (compact.prod c)
  have under {x} (i : x ∈ U) : Under S (max A L) (moved b x) := ⟨fun m s => le_max_of_le_left (le (x, m) ⟨i, s⟩), zero i⟩
  have o := mem_of_mem_nhds near
  refine ⟨S, ?_, c, max A L, by positivity, self ▸ under o, eventually_of_mem near fun x i => ⟨sub i, under i, fun m s => ?_, fun m s => by simp [zero i m s, self ▸ zero o m s]⟩⟩
  · rintro _ ⟨z, m, rfl⟩; exact times_mem (k.inside m.1) (Matrix.det_ne_zero_of_right_inverse (B := .of z.2) (inv_times (sub m.2)))
  grw [← le_max_right]; simpa [self, dist_eq_norm] using lip.dist_le_mul (x, m) ⟨i, s⟩ (one, m) ⟨o, s⟩

def gauge (s : ℝ) (y : GA n E) : ℝ := height y ^ s * Real.exp |detPos y|

variable [NeZero n]

theorem gauge_pos (s) (y : GA n E) : 0 < gauge s y := by have := height_pos y; unfold gauge; positivity

theorem exists_smear_le {S} (sub : S ⊆ invertibles n) (c : IsCompact S) (s) : ∃ C ≥ 0, ∀ {β u L A}, 0 ≤ L → 0 ≤ A → Under S L β → (∀ y, ‖u y‖ ≤ A * gauge s y) →
    ∀ y, ‖smear ι β u y‖ ≤ C * L * (A * gauge s y) := by
  have compact := c.image_of_continuousOn ((continuousOn_lift ι).mono sub).inv
  obtain ⟨⟨B, up⟩, T, slab⟩ := And.intro (Grand.Cusp.height_mul_compact compact) (exists_subset_slab_of_isCompact₂ compact)
  obtain ⟨D, pD, big, down⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop B).and (Grand.Cusp.height_compact compact))).exists
  refine ⟨D ^ |s| * T.exp * volume.real S, by positivity, fun {β u L A} pL pA under le y => ?_⟩
  rw [smear, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun m o => by simp [under.2 m o]]
  refine (norm_setIntegral_le_of_norm_le_const (C := L * (A * (D ^ |s| * height y ^ s * (Real.exp |detPos y| * T.exp)))) c.measure_lt_top fun m i => ?_).trans_eq (by rw [gauge]; ring)
  have := height_pos y; have := height_pos (y * (lift ι m)⁻¹)
  refine norm_mul_le_of_le (under.1 m i) ((le _).trans (mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity)) pA))
  · obtain p | p := le_total 0 s
    · rw [abs_of_nonneg p, ← Real.mul_rpow pD.le (by positivity)]; gcongr; exact (up y _ ⟨m, i, rfl⟩).trans (by gcongr)
    rw [abs_of_nonpos p, Real.rpow_neg_eq_inv_rpow, ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) ((inv_mul_le_iff₀ pD).2 (down y _ ⟨m, i, rfl⟩)) p
  grw [← Real.exp_add, detPos_mul, abs_add_le]; gcongr; exact mem_boundedDeterminantSet_iff.1 (slab ⟨m, i, rfl⟩)

omit [NeZero n] in
theorem exists_conjugate {C : Set (GA n E)} (c : IsCompact C) (ne : N ≠ 0) : ∃ M ≠ 0, ∃ B ≥ 0, ∀ c ∈ C, ∀ k, ∀ r ≥ 0, ∀ x : Fin n → Fin n → Adele E,
    (∀ i j, x i j ∈ small E M r) → ∀ i j, ((c⁻¹ * unipotent k x * c).1 - 1) i j ∈ small E N (B * r) := by
  obtain ⟨⟨Z, a, p⟩, W, b, q⟩ := And.intro (Grand.Cusp.exists_entries c.inv) (Grand.Cusp.exists_entries c)
  obtain ⟨M, ne, B, pB, scale⟩ := Bounded.exists_scale (a.mul b) ne
  refine ⟨M, ne, n * (n * B), by positivity, fun c mem k r pr x h i j => ?_⟩
  have each (a b) := scale _ (Set.mul_mem_mul (p _ (Set.inv_mem_inv.2 mem) i b) (q c mem a j)) r (((unipotent k x).1 - 1) b a) (by
    rw [Matrix.sub_apply, unipotent_apply, Matrix.one_apply, add_sub_cancel_left]; split_ifs; exacts [h .., ⟨by simpa, zero_mem _⟩])
  rw [show (c⁻¹ * unipotent k x * c).1 - 1 = c⁻¹.1 * ((unipotent k x).1 - 1) * c.1 by rw [mul_sub, sub_mul, mul_one, Units.inv_mul]; rfl]
  simp only [Matrix.mul_apply, Finset.sum_mul, mul_right_comm _ (((unipotent k x).1 - 1) _ _)]
  refine ⟨?_, sum_mem fun a _ => sum_mem fun b _ => (each a b).2⟩
  simp only [map_sum]
  exact (norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun b _ => (each a b).1).trans (by simp [mul_assoc])

variable {ι} {w : {w : InfinitePlace E // w.IsComplex}} (e : ∀ g a b, (ι g a b).2 w = g a b)
include e

theorem exists_lipschitz (k : IsKernel 1 b) (s) : ∃ C ≥ 0, ∃ ε > 0, ∀ {u A}, 0 ≤ A → IsCuspFormOfLevel N u → (∀ y, ‖u y‖ ≤ A * gauge s y) → ∀ y,
    ‖smear ι b u y‖ ≤ C * (A * gauge s y) ∧ ∀ r ∈ Set.Ico 0 ε, ∀ z : GA n E, (∀ i j, (z.1 - 1) i j ∈ small E N r) → (∀ i j, (z⁻¹.1 - 1) i j ∈ small E N r) →
      ‖smear ι b u (y * z) - smear ι b u y‖ ≤ C * r * (A * gauge s y) := by
  obtain ⟨S, sub, c, L, pL, self, near⟩ := exists_under k
  obtain ⟨⟨C, pC, bound⟩, ε, pε, near⟩ := And.intro (exists_smear_le ι sub c s) (Metric.eventually_nhds_iff.1 near)
  refine ⟨C * L, by positivity, ε, pε, fun {u A} pA h le y => ⟨bound pL pA self le y, fun r ⟨pr, lt⟩ z p q => ?_⟩⟩
  have mem : (archGL (compArch z))⁻¹ * z ∈ principal n N E := Spectrum.mem_principal.2 ⟨by simp, fun v => by
    simp only [map_mul, map_inv, Spectrum.comp_archGL, inv_one, one_mul]; rw [← map_inv]
    constructor <;> intro i j <;> rw [Spectrum.comp_sub_one]; exacts [(p i j).2 v, (q i j).2 v]⟩
  obtain ⟨g, eq⟩ := ι.surjective (compArch z)
  have close : ‖mat g - one‖ ≤ r := (pi_norm_le_iff_of_nonneg pr).2 fun i => (pi_norm_le_iff_of_nonneg pr).2 fun j =>
    le_of_eq_of_le (congrArg norm (by
      change g i j - _ = _
      rw [← e, show ι g = _ from eq]; by_cases z : i = j <;> simp [one, z, Matrix.one_apply, compArch_apply])) (((norm_le_pi_norm _ w).trans (norm_snd_le _)).trans (p i j).1)
  obtain ⟨-, ⟨-, zero⟩, under⟩ := near ((dist_eq_norm ..).trans_lt (close.trans_lt lt))
  obtain ⟨B, top⟩ := h.bounded
  have int {β : Mat n → ℂ} (i : Integrable β) : Integrable fun m => β m * u (y * (lift ι m)⁻¹) :=
    i.mul_bdd (h.continuous.measurable.fun_comp ((measurable_lift ι).fun_inv.const_mul y)).aestronglyMeasurable (.of_forall fun _ => top _)
  rw [← mul_inv_cancel_left (archGL (compArch z)) z, ← mul_assoc y, (h.smear ι k).level _ mem, show archGL (compArch z) = lift ι (mat g) by rw [lift, toGL_mat, ← eq],
    smear_mul ι k (mat_mem g), smear, smear, ← integral_sub (int (((contDiff_moved k).continuous.uncurry_left _).integrable_of_hasCompactSupport (.intro c zero))) (int k.self)]
  simp only [← sub_mul]
  have := gauge_pos s y
  exact (bound (by positivity) pA under le y).trans (by grw [close, mul_assoc C L])

theorem exists_gain (two : 2 ≤ n) (ne : N ≠ 0) (k : IsKernel 1 b) (s) : ∃ C ≥ 0, ∀ {u A}, 0 ≤ A → IsCuspFormOfLevel N u → (∀ y, ‖u y‖ ≤ A * gauge s y) →
    ∀ y, ‖smear ι b u y‖ ≤ C * A * gauge (s - (n * n : ℝ)⁻¹) y := by
  obtain ⟨⟨C, pC, ε, pε, lip⟩, ⟨S, c, red⟩, R, pR, sub⟩ := And.intro (exists_lipschitz (N := N) e k s) (And.intro (reduction n E) (exists_domain_subset E))
  obtain ⟨⟨M, nz, B, pB, near⟩, D, siegel⟩ := And.intro (exists_conjugate c ne) (Grand.Cusp.height_siegel c)
  refine ⟨C * max 1 ε⁻¹ * (B * (M * R)) * |D| ^ (n * n : ℝ)⁻¹, by positivity, fun {u A} pA h le y => ?_⟩
  obtain ⟨γ, t, anti, c, mem, rfl⟩ := red y
  obtain ⟨top, lip⟩ := lip pA h le (torus E t * c)
  replace h := h.smear ι k
  rw [mul_assoc (global γ), h.left, show gauge _ (global γ * (torus E t * c)) = gauge s (torus E t * c) / height (torus E t * c) ^ (n * n : ℝ)⁻¹ by
    rw [gauge, Grand.Cusp.height_global_mul, detPos_mul, detPos_global, zero_add, Real.rpow_sub (height_pos _), gauge]; ring]
  generalize smear ι b u = ψ at *
  have := gauge_pos s (torus E t * c); have := height_pos (torus E t * c)
  suffices ‖ψ (torus E t * c)‖ ≤ C * (max 1 ε⁻¹ * (B * (M * R * Real.exp (-(Bounded.spread t / n))))) * (A * gauge s (torus E t * c)) by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    grw [this, (siegel t c mem).2.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)), Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul,
      show n * Bounded.spread t * (n * n : ℝ)⁻¹ = Bounded.spread t / n by field_simp, Real.exp_neg]
    exact le_of_eq (by field_simp)
  obtain big | small := le_or_gt ε (B * (M * R * Real.exp (-(Bounded.spread t / n))))
  · grw [← big, ← le_max_right, inv_mul_cancel₀ pε.ne', mul_one, top]
  obtain ⟨k, pos, lt, gap⟩ := Bounded.exists_gap two anti
  have zero := Bounded.constant_term_mul h.continuous h.left ((isCuspidal_iff h.continuous h.left).2 h.cuspidal) nz pos lt (torus E t * c)
  have cm : Continuous fun (x : Fin n → Fin n → Adele E) i j => M * x i j := by fun_prop
  have int := Bounded.integrable_box (h.continuous.comp' (((continuous_unipotent (k := k)).comp' cm).mul_const (torus E t * c)))
  have : -ψ (torus E t * c) = ∫ x, ψ (unipotent k (fun i j => M * x i j) * (torus E t * c)) - ψ (torus E t * c) ∂(RamanujanBound.Cusp.box n E) := by
    rw [integral_sub int (integrable_const _), zero, integral_const, probReal_univ, one_smul, zero_sub]
  grw [← le_max_left, one_mul, ← norm_neg, this]
  refine (norm_integral_le_of_norm_le_const (Bounded.ae_mem_domain.mono fun x m => ?_)).trans_eq (by rw [probReal_univ, mul_one])
  have tiny (i j) := small_mono dvd_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (min_le_right (t j - t i) (-(Bounded.spread t / n)))) (by positivity))
    (Bounded.dilate_mul_mem (mul_mem_small (Bounded.natCast_mem_small M) (sub (m i j))) _)
  convert lip _ ⟨by positivity, small⟩ _ (near c mem k _ (by positivity) _ tiny) (by
    rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc c⁻¹, Bounded.unipotent_inv]; exact near c mem k _ (by positivity) _ (by simpa using tiny)) using 4
  rw [← mul_assoc _ _ c, Bounded.unipotent_mul_torus gap]; group

end

end FormsAsCovers.Infinity.True.ResonantSeries
