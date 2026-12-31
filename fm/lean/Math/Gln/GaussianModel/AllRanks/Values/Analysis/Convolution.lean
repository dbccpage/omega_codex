import Gln.GaussianModel.AllRanks.TestFunctions.PartialIntegrals

noncomputable section

namespace Grand.Value.Analysis
open MeasureTheory Filter Topology Set 𝔸 Test

variable {ι : Type} [Fintype ι] {φ ψ : Test ι ℝ} {N : ℕ} {S T : Test ι ℝ →ₗ[ℝ] ℝ} {K : Set (ι → 𝔸)}

def cv (φ ψ : Test ι ℝ) : Test ι ℝ := Test.map Complex.reCLM ((toComplex φ).conv (toComplex ψ))

theorem conv_toComplex (φ ψ : Test ι ℝ) (x) : (toComplex φ).conv (toComplex ψ) x = (∫ y, φ y * ψ (x - y) : ℝ) := by simp [conv_apply, ← integral_complex_ofReal]

theorem convolution_apply₃ (φ ψ : Test ι ℝ) (x) : cv φ ψ x = ∫ y, φ y * ψ (x - y) := congrArg Complex.re (conv_toComplex φ ψ x)

theorem convolution_comm₂ (φ ψ : Test ι ℝ) : cv φ ψ = cv ψ φ := by ext x; rw [convolution_apply₃, convolution_apply₃, ← integral_sub_left_eq_self _ _ x]; simp [mul_comm]

theorem sub_convolution (φ φ' ψ : Test ι ℝ) : cv (φ - φ') ψ = cv φ ψ - cv φ' ψ := by
  ext x
  have i (φ : Test ι ℝ) := (φ.mul (Test.translate x (reflect ψ))).integrable
  simpa [convolution_apply₃, sub_mul] using integral_sub (i φ) (i φ')

theorem convolution_translate (a) (φ ψ : Test ι ℝ) : cv φ (Test.translate a ψ) = Test.translate a (cv φ ψ) := by ext; simp [convolution_apply₃, sub_right_comm]

theorem translate_convolution (a) (φ ψ : Test ι ℝ) : cv (Test.translate a φ) ψ = Test.translate a (cv φ ψ) := by rw [convolution_comm₂, convolution_translate, convolution_comm₂]

theorem mirror_convolution (φ) (e : ∀ x, ψ (-x) = ψ x) (ξ) : mirror (cv φ ψ) ξ = mirror φ ξ * mirror ψ ξ := by
  rw [mirror_apply, show toComplex (cv φ ψ) = (toComplex φ).conv (toComplex ψ) by ext; simp [conv_toComplex, convolution_apply₃], transform_conv, transform_of_even e]
  simp [mirror_apply φ]

theorem level_convolution_dvd (a : φ.level ∣ N) (b : ψ.level ∣ N) : (cv φ ψ).level ∣ N :=
  (level_map_dvd ..).trans (level_conv_dvd ((level_map_dvd ..).trans a) ((level_map_dvd ..).trans b))

theorem exists_add_eq_of_convolution_ne_zero {x} (h : cv φ ψ x ≠ 0) : ∃ y, φ y ≠ 0 ∧ ∃ z, ψ z ≠ 0 ∧ y + z = x :=
  have ⟨y, h⟩ := exists_ne_zero_of_integral_ne_zero (convolution_apply₃ φ ψ x ▸ h)
  ⟨y, left_ne_zero_of_mul h, _, right_ne_zero_of_mul h, by simp⟩

theorem hasCompactSupport_convolution (a : HasCompactSupport φ) (b : HasCompactSupport ψ) : HasCompactSupport (cv φ ψ) := by
  rw [funext (convolution_apply₃ φ ψ)]; exact a.convolution (.mul ℝ ℝ) b

theorem compact_translate (c : HasCompactSupport φ) (a) : HasCompactSupport (Test.translate a φ) := c.comp_homeomorph (.subRight a)

theorem compact_dilate (c : HasCompactSupport φ) (a) : HasCompactSupport (dilate a φ) := c.comp_homeomorph (.smul a⁻¹)

def zoom (a : 𝔸ˣ) (φ : Test ι ℝ) : Test ι ℝ := (inorm a ^ Fintype.card ι)⁻¹ • dilate a φ

theorem integral_dilate (a) (φ : Test ι ℝ) : ∫ x, dilate a φ x = inorm a ^ Fintype.card ι * ∫ x, φ x := (integral_idele_smul a⁻¹ φ).trans (by simp)

theorem dilate_convolution (a) (φ ψ : Test ι ℝ) : dilate a (cv φ ψ) = cv (dilate a φ) (zoom a ψ) := by
  ext x
  simp only [dilate_apply, convolution_apply₃, zoom, Test.smul_apply, mul_smul_comm, integral_smul, ← integral_idele_smul a]
  simp [smul_sub, smul_smul]

theorem zoom_convolution (a) (φ ψ : Test ι ℝ) : zoom a (cv φ ψ) = cv (zoom a φ) (zoom a ψ) := by
  rw [zoom, dilate_convolution]; ext; simp [convolution_apply₃, zoom.eq_1 a φ, mul_assoc, integral_const_mul]

def Cont (T : Test ι ℝ →ₗ[ℝ] ℝ) : Prop := ∀ ⦃N : ℕ⦄, N ≠ 0 → ∃ k C, ∀ φ : Test ι ℝ, φ.level ∣ N → |T φ| ≤ C * φ.seminorm k

namespace Cont

theorem le (c : Cont T) (n : N ≠ 0) : ∃ k, ∃ C ≥ 0, ∀ φ : Test ι ℝ, φ.level ∣ N → |T φ| ≤ C * φ.seminorm k :=
  have ⟨k, C, h⟩ := c n
  ⟨k, |C|, abs_nonneg C, fun φ d => (h φ d).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (φ.seminorm_nonneg k))⟩

theorem sub (a : Cont S) (b : Cont T) : Cont (S - T) := fun N n => by
  obtain ⟨k, A, _, a⟩ := a.le n
  obtain ⟨l, B, _, b⟩ := b.le n
  refine ⟨k + l, A + B, fun φ d => ?_⟩
  grw [LinearMap.sub_apply, abs_sub, a φ d, b φ d, add_mul, φ.seminorm_mono (k.le_add_right l), φ.seminorm_mono (l.le_add_left k)]

theorem comp_mirror (c : Cont T) : Cont (T ∘ₗ mirror) := fun N n => by
  obtain ⟨k, A, _, a⟩ := c.le n
  obtain ⟨l, B, _, b⟩ := gauge_mirror_le ι k
  refine ⟨l, A * (B * N ^ l), fun φ d => ?_⟩
  grw [LinearMap.comp_apply, a _ (φ.level_mirror_dvd.trans d), seminorm_le_gauge, b, gauge_le d n le_rfl, mul_assoc, mul_assoc]

theorem hasSum (c : Cont T) (φ) : HasSum (fun j => coeff j φ * T (modulatedWindow j)) (T φ) := hasSum_modulatedWindow T (c φ.level_ne_zero)

theorem exists_summable (c : Cont T) (k : IsCompact K) (φ : Test ι ℝ) :
    ∃ u : WaveIndex ι → ℝ, Summable u ∧ ∀ j, ∀ a ∈ K, ‖coeff j (Test.translate a φ) * T (modulatedWindow j)‖ ≤ u j := by
  obtain ⟨N, n, d, m⟩ := (divisible_ne_zero.and ((divisible_dvd φ.level_ne_zero).and (eventually_subset_lattice (k.image continuous_finite)))).exists
  obtain ⟨R, _, r⟩ := (k.image continuous_real).isBounded.exists_pos_norm_le
  obtain ⟨k, C, _, c⟩ := c.le n
  obtain ⟨A, _, w⟩ := seminorm_wave_le_size_pow ι k
  obtain ⟨l, B, _, b⟩ := coeff_le_weight ι ℝ k
  refine ⟨_, ((WaveIndex.summable_weight ι).mul_left (B * (N ^ (9 * Fintype.card ι) * ((1 + R) ^ l * φ.seminorm l)))).mul_left (C * A), fun j a i => ?_⟩
  have := φ.seminorm_nonneg l
  have := j.one_le_weight
  have d := level_translate_dvd d (m _ ⟨a, i, rfl⟩)
  by_cases z : coeff j (Test.translate a φ) = 0
  · rw [z, zero_mul, norm_zero]; positivity
  have := (Test.translate a φ).seminorm_nonneg l
  grw [← r _ ⟨a, i, rfl⟩, ← seminorm_translate_le, ← Nat.le_of_dvd n.bot_lt d, ← b, norm_mul, Real.norm_eq_abs (T _), c _ ((fits_of_coeff z).level_dvd.trans d), w]
  exact le_of_eq (by ring)

theorem continuous (c : Cont T) (φ : Test ι ℝ) : Continuous fun a => T (Test.translate a φ) := continuous_iff_continuousAt.2 fun a => by
  obtain ⟨K, k, m⟩ := exists_compact_mem_nhds a
  obtain ⟨u, s, l⟩ := c.exists_summable k φ
  simp only [← (c.hasSum (Test.translate _ φ)).tsum_eq]
  exact (continuousOn_tsum (fun j => (((cv (modulatedWindow j) (reflect φ)).continuous.congr (by simp [convolution_apply₃, coeff_apply])).mul_const _).continuousOn) s l).continuousAt m

theorem cv (c : Cont T) (k : HasCompactSupport φ) (ψ : Test ι ℝ) : T (cv φ ψ) = ∫ a, φ a * T (Test.translate a ψ) := by
  obtain ⟨u, s, l⟩ := c.exists_summable k ψ
  have i (j : WaveIndex ι) : Integrable (Function.uncurry fun a x => φ a * (modulatedWindow j x * ψ (x - a))) (.prod volume volume) := by
    simpa only [mul_assoc] using! (φ.integrable.mul_prod (modulatedWindow j).integrable).mul_bdd (g := fun p => ψ (p.2 - p.1))
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => ψ.norm_le_seminorm 0 _)
  refine (c.hasSum _).unique ((hasSum_integral_of_dominated_convergence (fun j a => ‖φ a‖ * u j) (fun j => ?_) (fun j => .of_forall fun a => ?_)
    (.of_forall fun _ => s.mul_left _) ?_ (.of_forall fun a => (c.hasSum _).mul_left (φ a))).congr_fun fun j => ?_)
  · simpa [coeff_apply, integral_const_mul, mul_assoc] using ((i j).integral_prod_left.mul_const (T (modulatedWindow j))).1
  · by_cases z : φ a = 0
    · simp [z]
    · exact norm_mul_le_of_le le_rfl (l j a (subset_closure z))
  · simpa only [tsum_mul_left] using φ.integrable.norm.mul_const _
  · simp only [← mul_assoc, integral_mul_const]
    simp only [coeff_apply, convolution_apply₃, smul_eq_mul, Test.translate_apply, ← integral_const_mul]
    rw [integral_integral_swap (i j)]; simp only [mul_left_comm]

end Cont
end Grand.Value.Analysis
