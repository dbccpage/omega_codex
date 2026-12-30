import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.SharpCells
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.BackgroundMarking.Marks

noncomputable section
namespace FiniteCoverTheory.Converse.Global
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology MeasureTheory Set Real Metric
open GaussianFoundations.Rules (IsOpenProfile mass)
open GaussianFoundations.Integers (placesOver weight_pos)

variable {L : Lin} [World L] {Z : Flow} {w : ℕ} {ξ ε ρ δ : ℝ} {z : Z}

namespace Board
variable (B : Board L Z)

def markAt : SimpleFunc Z L.SubspaceFlag := (SlidingFunctions.Cells.Build.exists_simple (fun i => (B.isOpen i).measurableSet) B.mark).choose

theorem markAt_cases (z) : (∃ i, z ∈ B.U i ∧ B.markAt z = B.mark i) ∨ (∀ i, z ∉ B.U i) ∧ B.markAt z = 0 :=
  (SlidingFunctions.Cells.Build.exists_simple (fun i => (B.isOpen i).measurableSet) B.mark).choose_spec z

theorem markAt_eq {i} (m : z ∈ B.U i) : B.markAt z = B.mark i :=
  (B.markAt_cases z).elim (fun ⟨_, k, e⟩ => B.disjoint.eq (not_disjoint_iff.2 ⟨z, k, m⟩) ▸ e) fun h => (h.1 i m).elim

theorem markAt_lawSupportedIn_and_mean_zero (z) : (B.markAt z).LawSupportedIn (Icc (-B.β) B.β) ∧ (B.markAt z).mean = 0 := by
  obtain ⟨i, -, e⟩ | ⟨-, e⟩ := B.markAt_cases z <;> rw [e]
  exacts [⟨(B.stairs i).lawSupportedIn_of_isStepFlag, (B.stairs i).mean⟩,
    ⟨lawSupportedIn_Icc_iff.2 ⟨by simp [Flag.zero_apply, B.β_pos.le], fun t l => by simp [Flag.zero_apply, (B.β_pos.trans l).not_ge]⟩, mean_zero⟩]

def load (ξ ε : ℝ) : Nat.Primes →₀ ℝ := (Marks.weights (B.b - B.a + ε + 1) (ξ - B.b)).filter fun p => ξ - log p ∈ Icc (B.a - ε) B.b

theorem load_apply (ξ ε p) : B.load ξ ε p = if ξ - log p ∈ Icc (B.a - ε) B.b then log p / p else 0 := by
  simp only [load, Finsupp.filter_apply, Marks.weights_apply]; grind

theorem load_nonneg (ξ ε p) : 0 ≤ B.load ξ ε p := by rw [load_apply]; split_ifs; exacts [(weight_pos p).le, le_rfl]

theorem degree_load (ξ ε) : (B.μ • B.load ξ ε).degree = B.μ * (B.load ξ ε).degree := by
  simp [Finsupp.degree_apply, Finsupp.support_smul_eq B.μ_pos.ne', Finset.mul_sum]

def bad (ε ρ : ℝ) : Set Z := Z.pos ⁻¹' Icc (B.a - ε) (B.b + ε) ∩ ⋂ i, cthickening ρ (B.U i)ᶜ

theorem isCompact_bad (ε ρ) : IsCompact (B.bad ε ρ) := (Z.isCompact_preimage_pos isCompact_Icc).inter_right (isClosed_iInter fun _ => isClosed_cthickening)

theorem bad_mono (l : ε ≤ δ) : B.bad ε ε ⊆ B.bad δ δ := by unfold bad; gcongr; exact cthickening_mono l _

theorem tendsto_bad : Tendsto (fun ε => volume (B.bad ε ε)) (𝓝[>] 0) (𝓝 0) := by
  convert! tendsto_measure_biInter_gt (μ := volume) (s := fun ε => B.bad ε ε) (a := 0) (fun _ _ => (B.isCompact_bad ..).nullMeasurableSet)
    (fun _ _ _ => B.bad_mono) ⟨1, one_pos, (B.isCompact_bad ..).measure_ne_top⟩
  refine (measure_eq_zero_iff_ae_notMem.2 (B.full.mono fun z h m => ?_)).symm
  rw [mem_iInter₂] at m
  obtain ⟨i, k⟩ := h ⟨le_of_forall_pos_le_add fun ε p => by linarith [(m ε p).1.1], le_of_forall_pos_le_add fun ε p => (m ε p).1.2⟩
  exact (B.isOpen i).isClosed_compl.closure_subset ((closure_eq_iInter_cthickening _).ge (mem_iInter₂.2 fun ε p => mem_iInter.1 (m ε p).2 i)) k

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (C : Motives.Curve D Z)

theorem loads_load {c : ℝ} (p : 0 ≤ c) (ξ ε) :
    loads D (c • B.load ξ ε) = ENNReal.ofReal c • (weights D).restrict {ω | ξ - log ω.1 ∈ Icc (B.a - ε) B.b} := by
  ext S m
  rw [Measure.smul_apply, Measure.restrict_apply m, weights_apply, loads, Measure.finsetSum_apply,
    ← tsum_eq_sum (L := .unconditional _) fun _ n => by simp [Finsupp.notMem_support_iff.1 n], smul_eq_mul, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun q => ?_
  rw [Measure.smul_apply, Measure.map_apply measurable_prodMk_left m, Finsupp.smul_apply, load_apply, ← mul_assoc, ← ENNReal.ofReal_mul p]
  split_ifs with h <;> simp [h, -mem_Icc]; rfl

omit [Sheaves L] [Places L] in
theorem _root_.FiniteCoverTheory.Converse.Global.exists_weighs : ∃ G > 0, ∀ {L : Lin} [World L] {Z} (B : Board L Z) (ξ), ∀ ε ≥ 0,
    |(B.load ξ ε).degree - (B.b - B.a)| ≤ ε + G * exp (-(ξ - B.b) / 4) := by
  obtain ⟨G, p, h⟩ := PrimeWeights.out
  refine ⟨G, p, fun B ξ ε e => ?_⟩
  have mem q : q ∈ (B.load ξ ε).support ↔ ξ - log q ∈ Icc (B.a - ε) B.b := by
    rw [Finsupp.mem_support_iff, load_apply, ite_ne_right_iff, and_iff_left (weight_pos q).ne']
  have := h (ξ - B.b) (ξ - B.a + ε) (B.load ξ ε).support (by linarith [B.one_le]) (by simp only [mem]; grind) (by simp only [mem]; grind)
  rw [Finsupp.degree_apply, Finset.sum_congr rfl fun q m => (B.load_apply ..).trans (ite_eq_left ((mem q).1 m))]
  rw [abs_le] at *; constructor <;> linarith

def avg (ξ ε : ℝ) (z : Z) : L.SubspaceFlag := average D (B.μ • B.load ξ ε) (exp ξ) fun ω => B.markAt (z * (C.frob ω)⁻¹)

variable {B C}

theorem Fits.sees (h : B.Fits C) (n : 0 < w) {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {z : ι → Z} (δ0 : 0 < δ) (P : C.IsLocalizedTestProfile ξ (δ ^ 2) α)
    (pos : ∀ g, Z.pos (z g) ∈ Icc ξ (ξ + ε)) (small : ∀ g x, 0 < α g x → dist x (z g) ≤ ρ) (good : ∀ p : Nat.Primes, ξ - B.b ≤ log p → p ∈ C.good)
    (weight : |(B.load ξ ε).degree - (B.b - B.a)| ≤ δ ^ 2) (thin : ∀ g x, α g x * (B.b - B.a + 1) ≤ δ ^ 2)
    (bad : ∀ g, weights D {ω | z g * (C.frob ω)⁻¹ ∈ B.bad ε ρ} ≤ .ofReal (δ ^ 2)) :
    (h.back n).Sees ξ δ α (B.μ • B.load ξ ε) fun g ω => B.markAt (z g * (C.frob ω)⁻¹) := by
  have ⟨β0, μ0⟩ := And.intro B.β_pos B.μ_pos
  have w1 : (1 : ℝ) ≤ w := mod_cast n
  have le : B.β * B.μ ≤ w := by nlinarith [B.narrow, B.one_le, mul_pos β0 μ0]
  have meas g : Measurable fun ω => z g * (C.frob ω)⁻¹ := C.measurable_frob.inv.const_mul _
  refine ⟨δ0, P, fun g => ⟨fun p => mul_nonneg μ0.le (B.load_nonneg ..), exp_pos _,
    fun _ => B.markAt.finite_range.subset (range_comp_subset_range _ B.markAt),
    fun p U => h.isPart p _ ((B.markAt.measurableSet_preimage U).preimage (measurable_inv.const_mul (z g)))⟩,
    fun g ω => ⟨(B.markAt_lawSupportedIn_and_mean_zero _).1, (B.markAt_lawSupportedIn_and_mean_zero _).2, ?_⟩, ?_, fun g x => ?_, fun g => ?_⟩
  · obtain ⟨i, -, e⟩ | ⟨-, e⟩ := B.markAt_cases (z g * (C.frob ω)⁻¹) <;> rw [e]
    exacts [h.on i, (isLat_class _).zero]
  · rw [h.top_eq, degree_load, top, ← mul_assoc, ← mul_sub, abs_mul, abs_of_pos (mul_pos β0 μ0), mul_comm]
    gcongr
  · have e : ∑ p ∈ (B.μ • B.load ξ ε).support, log p / p = (B.load ξ ε).degree := by
      rw [Finsupp.support_smul_eq μ0.ne', Finsupp.degree_apply]
      exact Finset.sum_congr rfl fun p m => by rw [Finsupp.mem_support_iff] at m; rw [load_apply] at m ⊢; grind
    have : 0 ≤ α g x := (P.isOpen g).1 x
    grw [e, ← w1, mul_one, ← thin g x]; gcongr; linarith [(abs_le.1 weight).2, P.small]
  have m := (B.isCompact_bad ε ρ).measurableSet.preimage (meas g)
  refine ⟨indicator _ 1, (integrable_const 1).indicator m, ?_, ?_⟩
  · rw [integral_indicator_one m, B.loads_load μ0.le, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal μ0.le, ← mul_assoc, mul_comm]
    gcongr
    exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) ((Measure.restrict_apply_le ..).trans (bad g))
  refine ae_loads.2 fun p q => .of_forall fun v l => ?_
  have mem : ξ - log p ∈ Icc (B.a - ε) B.b := by_contra fun n => q.ne' (by rw [Finsupp.smul_apply, load_apply, ite_eq_right n, smul_zero])
  have nb : (p, v) ∉ (fun ω => z g * (C.frob ω)⁻¹) ⁻¹' B.bad ε ρ := fun k => l.ne (indicator_of_mem k _)
  obtain ⟨i, k⟩ : ∃ i, z g * (C.frob (p, v))⁻¹ ∉ cthickening ρ (B.U i)ᶜ := by
    by_contra! k
    refine nb ⟨?_, mem_iInter.2 k⟩
    rw [mem_preimage, Z.pos_mul, Z.pos_inv, C.pos_frob]; constructor <;> linarith [mem.1, mem.2, (pos g).1, (pos g).2]
  have inside x (d : dist x (z g) ≤ ρ) : x * (C.frob (p, v))⁻¹ ∈ B.U i :=
    by_contra fun n => k (mem_cthickening_of_dist_le _ _ _ _ n (by rwa [dist_mul_right, dist_comm]))
  rw [indicator_of_notMem nb]
  refine ⟨good p (by linarith [mem.2]), i, ?_, fun x a => ?_⟩
  · rw [B.markAt_eq (i := i) (by_contra fun n => k (self_subset_cthickening _ n))]; exact (rampDist₁_le_dist ..).trans (by simp)
  · simp [constIndicatorProfile, inside x (small g x a), load_apply, mem, -mem_Icc, mul_comm]

end Board

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (C : Motives.Curve D Z)

theorem eventually_rare {A : Set Z} (c : IsCompact A) (l : volume A < .ofReal δ) :
    ∀ᶠ t in atTop, weights D {ω | Z.real t * (C.frob ω)⁻¹ ∈ A} ≤ .ofReal δ := by
  rw [← Measure.measure_inv, c.inv.measure_eq_biInf_integral_hasCompactSupport] at l
  simp only [iInf_lt_iff] at l
  obtain ⟨f, cf, s, one, n, l⟩ := l
  obtain ⟨R, r⟩ := (Confined.of_continuous cf s).support
  filter_upwards [(C.equidistributed f cf s).eventually_le_const (ENNReal.ofReal_lt_ofReal_iff'.1 l).1] with t k
  have zero p (m : p ∉ Integers.primesIn (2 * R + 1) (t - R)) v : f (Z.real (-t) * C.frob (p, v)) = 0 := by_contra fun e => m <| by
    have := r _ e
    rw [Z.pos_mul, Z.pos_real, C.pos_frob] at this; rw [Integers.mem_primesIn]; grind
  have i p : Integrable (fun v => f (Z.real (-t) * C.frob (p, v))) (placesOver D p) := (cf.bounded_above_of_compact_support s).elim fun M b =>
    .of_bound (cf.measurable.comp ((C.measurable_frob.comp measurable_prodMk_left).const_mul _)).aestronglyMeasurable M (.of_forall fun _ => b _)
  rw [tsum_eq_sum (s := Integers.primesIn (2 * R + 1) (t - R)) fun p m => by simp only [zero p m, integral_zero, mul_zero]] at k
  refine (meas_le_lintegral₀ (f := fun ω => .ofReal (f (Z.real (-t) * C.frob ω)))
    (cf.measurable.comp (C.measurable_frob.const_mul _)).ennreal_ofReal.aemeasurable fun ω m => ?_).trans (le_trans ?_ (ENNReal.ofReal_le_ofReal k))
  · rw [one (by simpa [Z.real_neg, Z.real_comm] using m)]; simp
  rw [lintegral_weights, tsum_eq_sum (s := Integers.primesIn (2 * R + 1) (t - R)) fun p m => by simp only [zero p m]; simp,
    ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (weight_pos p).le (integral_nonneg fun v => n (Z.real (-t) * C.frob (p, v)))]
  exact Finset.sum_le_sum fun p _ => by
    rw [ENNReal.ofReal_mul (weight_pos p).le, ofReal_integral_eq_lintegral_ofReal (i p) (.of_forall fun _ => n _)]

variable {C} in
theorem Board.Fits.far_sees {B : Board L Z} (h : B.Fits C) (n : 0 < w) (d : δ ∈ Ioc 0 (1 / 2)) : ∀ᶠ p in far,
    (h.back n).Sees (place p) δ (fun _ : Unit => probe C p) (B.μ • B.load (place p) p.1) fun _ ω => B.markAt (Z.real p.2 * (C.frob ω)⁻¹) := by
  have δ0 := pow_pos d.1 2
  have b0 : 0 < B.b - B.a + 1 := by linarith [B.one_le]
  obtain ⟨ε, l, (p : 0 < ε)⟩ := ((B.tendsto_bad.eventually_lt_const (ENNReal.ofReal_pos.2 δ0)).and self_mem_nhdsWithin).exists
  obtain ⟨G, -, weighs⟩ := exists_weighs
  obtain ⟨M, good⟩ := ((eventually_cofinite.1 C.eventually_good).image fun p : Nat.Primes => log p).bddAbove
  have t := ((tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_atTop_add_const_right _ (-B.b) tendsto_place).atTop_div_const four_pos)).const_mul
    G).eventually_le_const (u := δ ^ 2 / 2) (by simpa)
  have rare : ∀ᶠ p in far, weights D {ω | Z.real p.2 * (C.frob ω)⁻¹ ∈ B.bad ε ε} ≤ .ofReal (δ ^ 2) :=
    eventually_far.2 (.of_forall fun _ => eventually_rare C (B.isCompact_bad ..) l)
  filter_upwards [eventually_isTestProfile_of_far C, eventually_dist_le_of_testProfile_pos C, far_small p, far_small (half_pos δ0), far_small (div_pos δ0 b0), tendsto_place.eventually_gt_atTop (M + B.b),
    t, rare] with q P small s1 s2 s3 high t rare
  refine h.sees n d.1 (P.widen (by linarith [s2.2]) (by nlinarith [d.1, d.2])) (fun _ => ?_) (fun _ => small)
    (fun p l => by_contra fun n => by linarith [good ⟨p, n, rfl⟩]) ((weighs B _ _ s1.1.le).trans ?_)
    (fun g x => (le_div_iff₀ b0).1 ((P.thin g x).trans s3.2)) fun _ => le_trans (measure_mono (preimage_mono (f := fun ω => _ * (C.frob ω)⁻¹) (B.bad_mono s1.2))) rare
  · rw [Z.pos_real, place]; constructor <;> linarith [s1.1]
  · simp only [Function.comp_apply, ← sub_eq_add_neg, ← neg_div] at t; linarith [s2.2]

end FiniteCoverTheory.Converse.Global
