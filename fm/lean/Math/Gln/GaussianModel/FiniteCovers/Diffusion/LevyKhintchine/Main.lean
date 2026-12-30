import Gln.GaussianModel.FiniteCovers.Diffusion.Defs
import Gln.GaussianModel.FiniteCovers.Diffusion.PowersInShell
import Gln.GaussianModel.FiniteCovers.Cells.Defs
import Gln.GaussianModel.FiniteCovers.Diffusion.LevyKhintchine.ExplicitFormulaInequality
import Gln.GaussianModel.FiniteCovers.Diffusion.LevyKhintchine.TestFunctionEnergy

namespace FiniteCoverTheory.Diffusion
open GaussianFoundations GaussianFoundations.Zeros MeasureTheory Set Filter Topology Levy
open GaussianFoundations.Zeros.Formula (half)
open scoped ENNReal

variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {S : Spectrum Z}

theorem sqrt_energy_le (g : S.Gives 𝓔) {A B : Z → ℝ} (a : 𝓔.Fin A) (b : 𝓔.Fin B) : √(𝓔.E A) ≤ √(𝓔.E (A + B)) + √(𝓔.E B) := by
  rw [energy_eq g a, energy_eq g b, energy_eq g (𝓔.add a b).1]
  exact Converges.sqrt_le (.of_fin g a) (.of_fin g b)

variable [Linear Z] (k : 𝓔.Crosses κ) (g : S.Gives 𝓔)
include k g

theorem lipschitz_le (b : ℝ) : ∃ C > 0, ∀ (α : Z → ℝ) (K : ℝ), 0 ≤ α → (∀ z, α z ≠ 0 → |Z.pos z| ≤ b) →
    (∀ x y, |α x - α y| ≤ K * dist x y) → 𝓔.Fin α ∧ 𝓔.E α ≤ C * K ^ 2 := by
  obtain ⟨ϑ, m, p, C, c, h⟩ := energy_le_of_weil g b
  obtain ⟨ρ, r, -, o, q⟩ := exists_quadratic m p
  obtain ⟨D, d, l⟩ := meanSquareTranslationDist_lipschitz Z b
  let F := D * (2 * |b| + 1) ^ 2
  refine ⟨(C * F + (D + F) * |weil S ρ|) / 2 + 1, by positivity, fun α K n (w : Within b α) lip => ?_⟩
  have a := IsOpenProfile.of_continuous (LipschitzWith.of_dist_le' (f := α) lip).continuous w.compact n
  replace l := l α K w lip
  have s : square α ≤ F * K ^ 2 := by
    have := l (Z.real (2 * |b| + 1))
    rw [meanSquareTranslationDist_eq a.isBdd, w.integral_far (by rw [Z.pos_real]; grind), Cells.dist_real_one, sq_abs] at this
    linarith [square_nonneg α, show F * K ^ 2 = D * (2 * |b| + 1) ^ 2 * K ^ 2 from rfl]
  refine (h α ((D + F) * K ^ 2 * weil S ρ) a w fun N t z _ u => ?_).imp_right fun e => ?_
  · have v : 0 ≤ ((D + F) * K ^ 2) • ρ - N := sub_nonneg.2 fun x => by
      have : 0 ≤ ϑ x := p x
      grw [u, l, s, Pi.smul_apply, smul_eq_mul, ← q]; linarith
    have := (integral_nonneg v).trans (integral_le_weil g k (sub_mem (Submodule.smul_mem _ _ r) t) (by simp [o, z]) (.of_forall v)).2
    rwa [weil_sub (Submodule.smul_mem _ _ r) t, weil_smul, sub_nonneg] at this
  · grw [e, s]; nth_grw 1 [le_abs_self (weil S ρ)]; linarith [sq_nonneg K]

omit k in
theorem Steep.exists_test_weil_le_dist_sq_le (steep : Steep 𝓔) {η : ℝ} (pos : 0 < η) :
    ∃ N ∈ flowTestFunctions Z, 0 ≤ N ∧ N 1 = 0 ∧ weil S N ≤ η ∧ ∀ᶠ x in 𝓝 1, dist x 1 ^ 2 ≤ N x := by
  obtain ⟨ϑ, θ, p, o, C, c, near⟩ := smoothed S 1
  obtain ⟨L, l, low⟩ := le_half Z 1 1
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt pos (8 * L / ϑ 1 * (2 + C))
  obtain ⟨s, ⟨s₀, s₁⟩, m, m₀, n, χ, f, cost, shell⟩ := steep (min ε (18 * L)⁻¹) (by positivity)
  have a (j) := (𝓔.profile (f j).1).isBdd
  obtain ⟨β, t, k, close⟩ := ((frequently_test 𝓔).and_eventually (eventually_peak.and
    ((tendsto_finsetSum .univ fun j _ => tendsto_square (a j)).eventually_le_const (u := (18 * L)⁻¹ * m * s ^ 2)
      (by rw [Finset.sum_const_zero]; positivity)))).exists
  choose test near using fun j => near _ (a j) (f j).2 β t k
  have b (j) := bdd_half (k.bdd.conv (a j))
  have nn (x) : 0 ≤ ∑ j, meanSquareTranslationDist (half * conv β (χ j)) x := Finset.sum_nonneg fun _ _ => wobble_nonneg ..
  replace shell (x) (u : s / 4 ≤ dist x 1) (v : dist x 1 ≤ s) : m * s ^ 2 ≤ 4 * L * ∑ j, meanSquareTranslationDist (half * conv β (χ j)) x := by
    have h (j) : meanSquareTranslationDist (χ j) x ≤
        L * (2 * meanSquareTranslationDist (half * conv β (χ j)) x + 8 * square (half * conv β (χ j) - half * χ j) + s ^ 2 * (𝓔.E (χ j) + square (χ j))) := by
      have := square_nonneg (χ j)
      grw [low _ (a j) (f j).2 x (by simpa using (Z.abs_pos_sub_le x 1).trans (show _ ≤ 1 by linarith)),
        meanSquareTranslationDist_le_add (bdd_half (a j)) (b j), v, ← 𝓔.nonneg (f j).1, zero_add]
    have := (shell x u v).trans (Finset.sum_le_sum fun j _ => h j)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at this
    simp only [← Finset.mul_sum] at this
    grw [close, show ∑ j, (𝓔.E (χ j) + square (χ j)) ≤ _ from cost, min_le_right] at this
    field_simp at this
    linarith
  refine ⟨(8 * L / ϑ 1 / m) • ∑ j, ϑ * meanSquareTranslationDist (half * conv β (χ j)), Submodule.smul_mem _ _ (sum_mem fun j _ => test j),
    smul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg p (wobble_nonneg _)), by simp, ?_, ?_⟩
  · have h (j) : weil S (ϑ * meanSquareTranslationDist (half * conv β (χ j))) ≤ (2 + C) * (𝓔.E (χ j) + square (χ j)) := by
      linarith [neg_le_of_abs_le (near j), energy_conv_le g k t (f j).1, square_nonneg (χ j), mul_nonneg c (𝓔.nonneg (f j).1)]
    grw [weil_smul, weil_sum _ test, Finset.sum_le_sum fun j _ => h j, ← Finset.mul_sum, show ∑ j, (𝓔.E (χ j) + square (χ j)) ≤ _ from cost,
      min_le_left, ← small]
    exact le_of_eq (by field_simp)
  filter_upwards [((flowTestFunctions.continuous θ).tendsto 1).eventually_const_le (half_lt_self o), Metric.closedBall_mem_nhds 1 s₀] with x u v
  obtain rfl | ne := eq_or_ne x 1
  · simp
  obtain ⟨i, hi, lo⟩ := exists_pow ne v s₁
  have h := shell _ lo ((Cells.dist_pow_le x i).trans hi)
  grw [Finset.sum_le_sum fun j _ => meanSquareTranslationDist_pow (b j) x i, ← Finset.mul_sum, ← hi] at h
  have : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; simp at lo; linarith)
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, ← Finset.mul_sum, smul_eq_mul]
  have := nn x
  grw [← u]
  field_simp at h ⊢
  linarith

theorem Steep.explicit (s : Steep 𝓔) : Explicit S κ := by
  have h (A) (a : A ∈ flowTestFunctions Z) (C) (l : ∀ z, |A z| ≤ C * dist z 1 ^ 2) (η) (p : 0 < η) : Integrable A κ ∧ weil S A - ∫ z, A z ∂κ ≤ |C| * η := by
    obtain ⟨N, t, n, o, w, near⟩ := s.exists_test_weil_le_dist_sq_le g p
    have i := ((integral_le_weil g k t o (.of_forall n)).1).smul |C|
    replace t := Submodule.smul_mem _ |C| t
    obtain ⟨j, h⟩ := integral_le_weil g k (sub_mem t a) (by simpa [o] using l 1) (near.mono fun z h => sub_nonneg.2 <|
      (le_of_abs_le (l z)).trans (mul_le_mul (le_abs_self C) h (sq_nonneg _) (abs_nonneg C)))
    replace j : Integrable A κ := by simpa using i.sub j
    simp only [weil_sub t a, integral_sub' i j, weil_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul] at h
    exact ⟨j, by linear_combination h + |C| * (w + integral_nonneg (μ := κ) n)⟩
  rintro A a ⟨C, l⟩
  have u := Formula.le_of_small (by fun_prop) fun η p => (h A a C l η p).2
  have v := Formula.le_of_small (by fun_prop) fun η p => (h _ (neg_mem a) C (by simpa) η p).2
  simp only [weil_neg, integral_neg'] at v
  exact ⟨(h A a C l 1 one_pos).1, by rw [weil] at u v; linarith⟩

theorem Explicit.energy_le (e : Explicit S κ) (b : ℝ) : ∃ C > 0, ∃ b', ∀ (α : Z → ℝ) (M : ℝ), IsOpenProfile α → α ≤ 1 →
    (∀ z, α z ≠ 0 → |Z.pos z| ≤ b) → 0 ≤ M → ∫⁻ u in {u | |Z.pos u| ≤ b'}, .ofReal (variation α u) ∂κ ≤ .ofReal M →
      𝓔.Fin α ∧ 𝓔.E α ≤ C * (mass α + M) := by
  obtain ⟨ϑ, m, p, C, c, h⟩ := energy_le_of_weil g b
  obtain ⟨ρ, r, n, o, q⟩ := exists_quadratic m p
  obtain ⟨b', s⟩ := exists_within (flowTestFunctions.compact m)
  obtain ⟨T, top⟩ := (flowTestFunctions.isBdd m).bdd
  have T₀ := (abs_nonneg _).trans (top 1)
  have R := integral_nonneg (μ := κ) n
  refine ⟨(C + T + 1 + ∫ z, ρ z ∂κ) / 2, by positivity, b', fun α M a one w M₀ var => ?_⟩
  have μ := mass_nonneg a.nonneg
  have unit (z) : 0 ≤ α z ∧ α z ≤ 1 := ⟨a.nonneg z, one z⟩
  have sq : square α ≤ mass α := integral_mono (integrable_sq a.isBdd) a.isBdd.integrable fun z => by dsimp only; nlinarith [unit z]
  have wob (x) : meanSquareTranslationDist α x ≤ variation α x :=
    integral_mono (integrable_sq (bdd_change a.isBdd x)) (bdd_change a.isBdd x).abs.integrable fun z =>
      (sq_abs _).ge.trans (pow_le_of_le_one (abs_nonneg _) (by have := unit z; have := unit (z * x); rw [change]; grind) two_ne_zero)
  refine (h α (T * M + mass α * ∫ z, ρ z ∂κ) a w fun N t _ K u => ?_).imp_right fun e => ?_
  · obtain ⟨i, e⟩ := e N t K
    have j := (integral_le_weil g k r o (.of_forall n)).1.const_mul (mass α)
    suffices ∫ x, N x - mass α * ρ x ∂κ ≤ T * M by rw [integral_sub i j, integral_const_mul] at this; rw [weil]; linarith
    refine (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (i.sub j)).trans_le
      ((sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_))
    grw [ENNReal.ofReal_mul T₀, ← var, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator (isCompact_within Z b').measurableSet]
    refine lintegral_mono fun x => ?_
    have l : N x - mass α * ρ x ≤ ϑ x * variation α x := by
      have : 0 ≤ ϑ x := p x
      grw [u, wob, sq, ← q]; linarith
    refine le_indicator_apply (fun _ => ?_) fun n => (ENNReal.ofReal_of_nonpos (l.trans (by simp [s.zero n]))).le
    rw [← ENNReal.ofReal_mul T₀]
    exact ENNReal.ofReal_le_ofReal (l.trans (mul_le_mul_of_nonneg_right (le_of_abs_le (top x)) ((wobble_nonneg ..).trans (wob x))))
  · grw [e, sq]; linarith [mul_nonneg c M₀, mul_nonneg T₀ μ, mul_nonneg R M₀]

end FiniteCoverTheory.Diffusion
