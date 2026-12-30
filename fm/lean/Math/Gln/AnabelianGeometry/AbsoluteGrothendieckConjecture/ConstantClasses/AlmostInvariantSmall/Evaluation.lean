import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Preliminaries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostInvariantBound.UnitParts

namespace AbsoluteGrothendieck.ConstantClassPlane.AlmostInvariantSmall₂

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.R AbsoluteGrothendieck.UniformSenBounds.Core MvPowerSeries Filter Topology

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

def restrictScaledAtY (cs y0 : K) (f : IteratedPowerSeries K) : MvPowerSeries (Fin 1) K :=
  fun t => cs ^ (t 0) * ∑' j : ℕ, co f (t 0) j * y0 ^ j

theorem coeff_restrictScaledAtY (cs y0 : K) (f : IteratedPowerSeries K) (t : Fin 1 →₀ ℕ) :
    coeff t (restrictScaledAtY cs y0 f) = cs ^ (t 0) * ∑' j : ℕ, co f (t 0) j * y0 ^ j := rfl

variable {r ρ : ℝ}

theorem tendsto_planeCoeff_mul_pow_zero (hr : 0 < r) (hρ : 0 < ρ) {y0 : K} (hy : ‖y0‖ ≤ ρ) {f : IteratedPowerSeries K}
    (hf : T2 r ρ f) (i : ℕ) : Tendsto (fun j : ℕ => co f i j * y0 ^ j) cofinite (𝓝 0) := by
  have hri : 0 < r ^ i := pow_pos hr i
  have h1 : Tendsto (fun j : ℕ => ‖co f i j‖ * r ^ i * ρ ^ j) cofinite (𝓝 0) := by
    have h0 := Tendsto.comp hf (Prod.mk_right_injective i).tendsto_cofinite
    simpa only [Function.comp_def] using h0
  have h2 := h1.div_const (r ^ i)
  rw [zero_div] at h2
  refine squeeze_zero_norm (fun j => ?_) h2
  rw [norm_mul, norm_pow, le_div_iff₀ hri]
  have : ‖y0‖ ^ j ≤ ρ ^ j := pow_le_pow_left₀ (norm_nonneg _) hy j
  calc ‖co f i j‖ * ‖y0‖ ^ j * r ^ i ≤ ‖co f i j‖ * ρ ^ j * r ^ i := by gcongr
    _ = ‖co f i j‖ * r ^ i * ρ ^ j := by ring

theorem summable_planeCoeff_mul_pow (hr : 0 < r) (hρ : 0 < ρ) {y0 : K} (hy : ‖y0‖ ≤ ρ) {f : IteratedPowerSeries K}
    (hf : T2 r ρ f) (i : ℕ) : Summable (fun j : ℕ => co f i j * y0 ^ j) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (tendsto_planeCoeff_mul_pow_zero hr hρ hy hf i)

theorem norm_coeff_restrictScaledAtY_le (hr : 0 < r) (hρ : 0 < ρ) {cs y0 : K} (hc : ‖cs‖ = r) (hy : ‖y0‖ ≤ ρ)
    {f : IteratedPowerSeries K} (hf : T2 r ρ f) (t : Fin 1 →₀ ℕ) : ‖coeff t (restrictScaledAtY cs y0 f)‖ ≤ g2 r ρ f := by
  rw [coeff_restrictScaledAtY, norm_mul, norm_pow, hc]
  set i := t 0
  have hri : 0 < r ^ i := pow_pos hr i
  rw [mul_comm, ← le_div_iff₀ hri]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (div_nonneg (g2_nonneg hr hρ f) hri.le) (fun j => ?_)
  rw [le_div_iff₀ hri, norm_mul, norm_pow]
  have h1 := g2_le hr hρ hf i j
  have : ‖y0‖ ^ j ≤ ρ ^ j := pow_le_pow_left₀ (norm_nonneg _) hy j
  calc ‖co f i j‖ * ‖y0‖ ^ j * r ^ i ≤ ‖co f i j‖ * ρ ^ j * r ^ i := by gcongr
    _ = ‖co f i j‖ * r ^ i * ρ ^ j := by ring
    _ ≤ g2 r ρ f := h1

theorem norm_tsum_coeff_mul_pow_le_gaussNorm (hρ : 0 < ρ) {y0 : K} (hy : ‖y0‖ ≤ ρ) {f : PowerSeries K} (hf : Conv ρ f) :
    ‖∑' j : ℕ, PowerSeries.coeff j f * y0 ^ j‖ ≤ g1 ρ f := by
  have h0 : 0 ≤ g1 ρ f := (mul_nonneg (norm_nonneg _) (pow_pos hρ 0).le).trans (g1_le hρ hf 0)
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg h0 (fun j => ?_)
  rw [norm_mul, norm_pow]
  have : ‖y0‖ ^ j ≤ ρ ^ j := pow_le_pow_left₀ (norm_nonneg _) hy j
  calc ‖PowerSeries.coeff j f‖ * ‖y0‖ ^ j ≤ ‖PowerSeries.coeff j f‖ * ρ ^ j := by gcongr
    _ ≤ g1 ρ f := g1_le hρ hf j

theorem restrictScaledAtY_tate (hr : 0 < r) (hρ : 0 < ρ) {cs y0 : K} (hc : ‖cs‖ = r) (hy : ‖y0‖ ≤ ρ)
    {f : IteratedPowerSeries K} (hf : T2 r ρ f) : restrictScaledAtY cs y0 f ∈ polyradiusTateAlgebra K 1 (fun _ => (1 : ℝ)) := by
  show MvPowerSeries.IsRestricted _ _
  rw [isRestricted_one_iff_tendsto_norm_coeff]
  obtain ⟨hconv, htend⟩ := (T2_slice hr hρ f).mp hf
  have hinj : Function.Injective (fun t : Fin 1 →₀ ℕ => t 0) := by
    intro a b hab
    rw [finsupp_fin_one_eq_single₃ a, finsupp_fin_one_eq_single₃ b]
    simp only at hab
    rw [hab]
  have h2 : Tendsto (fun t : Fin 1 →₀ ℕ => g1 ρ (PowerSeries.coeff (t 0) f) * r ^ (t 0)) cofinite (𝓝 0) := by
    have := htend.comp (Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite)
    exact this
  refine squeeze_zero_norm (fun t => ?_) h2
  rw [norm_norm, coeff_restrictScaledAtY, norm_mul, norm_pow, hc, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_tsum_coeff_mul_pow_le_gaussNorm hρ hy (hconv _)) (pow_pos hr _).le

theorem restrictScaledAtY_gauss_le (hr : 0 < r) (hρ : 0 < ρ) {cs y0 : K} (hc : ‖cs‖ = r) (hy : ‖y0‖ ≤ ρ)
    {f : IteratedPowerSeries K} (hf : T2 r ρ f) : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (restrictScaledAtY cs y0 f) ≤ g2 r ρ f := by
  refine polyradiusGaussNorm_le_of_forall_le (g2_nonneg hr hρ f) (fun t => ?_)
  rw [fin_one_prod_one_pow, mul_one]
  exact norm_coeff_restrictScaledAtY_le hr hρ hc hy hf t

theorem restrictScaledAtY_sub (hr : 0 < r) (hρ : 0 < ρ) {cs y0 : K} (hy : ‖y0‖ ≤ ρ) {f g : IteratedPowerSeries K}
    (hf : T2 r ρ f) (hg : T2 r ρ g) : restrictScaledAtY cs y0 (f - g) = restrictScaledAtY cs y0 f - restrictScaledAtY cs y0 g := by
  refine MvPowerSeries.ext fun t => ?_
  rw [map_sub, coeff_restrictScaledAtY, coeff_restrictScaledAtY, coeff_restrictScaledAtY]
  have e : ∀ j, co (f - g) (t 0) j * y0 ^ j = co f (t 0) j * y0 ^ j - co g (t 0) j * y0 ^ j := by
    intro j; simp only [co, map_sub]; ring
  simp only [e]
  rw [(summable_planeCoeff_mul_pow hr hρ hy hf _).tsum_sub (summable_planeCoeff_mul_pow hr hρ hy hg _), mul_sub]

theorem restrictScaledAtY_mul (hr : 0 < r) (hρ : 0 < ρ) {cs y0 : K} (hy : ‖y0‖ ≤ ρ) {f g : IteratedPowerSeries K}
    (hf : T2 r ρ f) (hg : T2 r ρ g) : restrictScaledAtY cs y0 (f * g) = restrictScaledAtY cs y0 f * restrictScaledAtY cs y0 g := by
  refine MvPowerSeries.ext fun t => ?_
  obtain ⟨n, rfl⟩ : ∃ n, t = Finsupp.single 0 n := ⟨t 0, finsupp_fin_one_eq_single₃ t⟩
  have hprod : ∀ i j, Summable fun x : ℕ × ℕ =>
      (co f i x.1 * y0 ^ x.1) * (co g j x.2 * y0 ^ x.2) := fun i j => by
    have h0 := tendsto_mul_cofinite_nhds_zero (tendsto_planeCoeff_mul_pow_zero hr hρ hy hf i) (tendsto_planeCoeff_mul_pow_zero hr hρ hy hg j)
    exact NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero h0
  have hcauchy : ∀ i j, (∑' u, co f i u * y0 ^ u) * (∑' v, co g j v * y0 ^ v) =
      ∑' L, ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal L, (co f i uv.1 * y0 ^ uv.1) * (co g j uv.2 * y0 ^ uv.2) :=
    fun i j => (summable_planeCoeff_mul_pow hr hρ hy hf i).tsum_mul_tsum_eq_tsum_sum_antidiagonal
      (summable_planeCoeff_mul_pow hr hρ hy hg j) (hprod i j)
  have hsum : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal n, Summable fun L =>
      ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal L, (co f ij.1 uv.1 * y0 ^ uv.1) * (co g ij.2 uv.2 * y0 ^ uv.2) :=
    fun ij _ => summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun u => co f ij.1 u * y0 ^ u) (g := fun u => co g ij.2 u * y0 ^ u) (hprod ij.1 ij.2)
  have hterm : ∀ L, co (f * g) n L * y0 ^ L = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal L, (co f ij.1 uv.1 * y0 ^ uv.1) * (co g ij.2 uv.2 * y0 ^ uv.2) := by
    intro L
    rw [co_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun uv huv => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    rw [← this, pow_add]; ring
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, coeff_restrictScaledAtY]
  simp only [Finsupp.single_eq_same]
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  simp only [Function.Embedding.coe_prodMap, Prod.map_fst, Prod.map_snd,
    Function.Embedding.coeFn_mk, coeff_restrictScaledAtY, Finsupp.single_eq_same]
  have hn : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [← hcauchy, ← hn, pow_add]
  ring

theorem restrictScaledAtY_act (hr : 0 < r) (hρ : 0 < ρ) {cs y0 : K} (hcs : cs ≠ 0) (hy : ‖y0‖ ≤ ρ)
    (σ : K →+* K) (hσ : ∀ x, ‖σ x‖ = ‖x‖) (hσy : σ y0 = y0) (lam : K) {f : IteratedPowerSeries K} (hf : T2 r ρ f) :
    restrictScaledAtY cs y0 (coeffMapRescale σ lam f) = twistedSeries (lam * cs / σ cs) σ (restrictScaledAtY cs y0 f) := by
  refine MvPowerSeries.ext fun t => ?_
  rw [coeff_twF, coeff_restrictScaledAtY, coeff_restrictScaledAtY]
  have hcont : Continuous σ := AddMonoidHomClass.continuous_of_bound σ 1 (fun x => by rw [hσ, one_mul])
  have hmap : σ (∑' j, co f (t 0) j * y0 ^ j) = ∑' j, σ (co f (t 0) j) * y0 ^ j := by
    rw [((summable_planeCoeff_mul_pow hr hρ hy hf (t 0)).hasSum.map σ hcont).tsum_eq.symm]
    congr 1; funext j; simp [map_mul, map_pow, hσy]
  have e : ∀ j, co (coeffMapRescale σ lam f) (t 0) j * y0 ^ j = lam ^ (t 0) * (σ (co f (t 0) j) * y0 ^ j) := by
    intro j; rw [planeCoeff_coeffMapRescale]; ring
  simp only [e]
  rw [tsum_mul_left, map_mul, map_pow, hmap]
  have hσc : σ cs ≠ 0 := by intro h; apply hcs; rw [← norm_eq_zero, ← hσ, h, norm_zero]
  rw [div_pow, mul_pow]
  field_simp

theorem restrictScaledAtY_ex (cs y0 b c : K) :
    restrictScaledAtY cs y0 (ex b c) = MvPowerSeries.C (∑' j : ℕ, (c * y0) ^ j / (j.factorial : K)) *
      expSeriesOneVar (cs * b) := by
  refine MvPowerSeries.ext fun t => ?_
  rw [coeff_restrictScaledAtY, coeff_C_mul]
  show _ = _ * ((cs * b) ^ (t 0) / ((t 0).factorial : K))
  have e : ∀ j, co (ex b c) (t 0) j * y0 ^ j = b ^ (t 0) / ((t 0).factorial : K) * ((c * y0) ^ j / (j.factorial : K)) := by
    intro j; rw [co_ex]; ring
  simp only [e]
  rw [tsum_mul_left, mul_pow]
  ring

theorem tsum_mem_subfield_of_isClosed₂ {ι : Type*} {F : Subfield K} (hF : IsClosed (F : Set K)) {f : ι → K}
    (hf : ∀ i, f i ∈ F) : ∑' i, f i ∈ F := by
  by_cases hs : Summable f
  · exact hF.mem_of_tendsto hs.hasSum (Eventually.of_forall fun s => sum_mem fun i _ => hf i)
  · rw [tsum_eq_zero_of_not_summable hs]; exact zero_mem F

theorem restrictScaledAtY_mem {F : Subfield K} (hF : IsClosed (F : Set K)) {cs y0 : K} (hc : cs ∈ F) (hy : y0 ∈ F)
    {f : IteratedPowerSeries K} (hf : InF F f) (t : Fin 1 →₀ ℕ) : coeff t (restrictScaledAtY cs y0 f) ∈ F := by
  rw [coeff_restrictScaledAtY]
  exact mul_mem (pow_mem hc _) (tsum_mem_subfield_of_isClosed₂ hF fun j => mul_mem (hf _ _) (pow_mem hy _))

end

end AbsoluteGrothendieck.ConstantClassPlane.AlmostInvariantSmall₂
