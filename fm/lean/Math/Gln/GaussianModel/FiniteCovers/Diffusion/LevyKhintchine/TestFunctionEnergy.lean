import Gln.GaussianModel.FiniteCovers.Diffusion.LevyKhintchine.QuadraticForm
import Gln.GaussianModel.FiniteCovers.Diffusion.LevyKhintchine.MeanSquareTranslation
import Gln.GaussianModel.FiniteCovers.Cells.LinearFlows

noncomputable section
namespace FiniteCoverTheory.Diffusion.Levy
open GaussianFoundations GaussianFoundations.Zeros MeasureTheory Set
open GaussianFoundations.Zeros.Formula (half half_pos')
variable {Z : Flow} {𝓔 : Energy Z} {S : Spectrum Z} {A : Z → ℝ}

theorem conv_transpose (x) : conv (transpose A) A x = (half x)⁻¹ * ∫ z, (half * A : Z → ℝ) (z * x) * (half * A : Z → ℝ) z := by
  rw [conv_apply', ← integral_inv_eq_self, ← integral_const_mul]
  exact congrArg _ (funext fun z => by have := half_pos' x; simp [transpose, ← Formula.half_sq]; field_simp)

theorem traceSq_near (S : Spectrum Z) (b : ℝ) : ∃ ϑ ∈ flowTestFunctions Z, 0 ≤ ϑ ∧ 0 < ϑ 1 ∧ ∃ C ≥ 0, ∀ χ ∈ flowTestFunctions Z, Within b χ →
    ϑ * meanSquareTranslationDist (half * χ) ∈ flowTestFunctions Z ∧ |2 * traceSq S.τ χ - weil S (ϑ * meanSquareTranslationDist (half * χ))| ≤ C * square (half * χ) := by
  let φ : ContDiffBump (0 : ℝ) := ⟨2 * |b| + 1, _, by positivity, lt_add_one _⟩
  let ϑ (z : Z) := φ (Z.pos z) * Real.exp (-(Z.pos z / 2)) / 2
  have m : ϑ ∈ flowTestFunctions Z := flowTestFunctions.comp_pos (φ := fun t => φ t * Real.exp (-(t / 2)) / 2) ((φ.contDiff.mul (by fun_prop)).div_const 2)
    φ.hasCompactSupport.mul_right.mul_right
  have p : 0 ≤ ϑ := fun z => div_nonneg (mul_nonneg φ.nonneg (Real.exp_nonneg _)) zero_le_two
  have μ := mass_nonneg p
  have ν := comass_nonneg p
  refine ⟨ϑ, m, p, by simp [ϑ, φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)],
    4 * (mass ϑ + comass ϑ + |S.τ ϑ|), by positivity, fun χ t w => ?_⟩
  have a := bdd_half (flowTestFunctions.isBdd t)
  have e : ϑ * meanSquareTranslationDist (half * χ) + conv (transpose χ) χ = (2 * square (half * χ)) • ϑ := by
    ext x
    rw [Pi.add_apply, Pi.mul_apply, conv_transpose, meanSquareTranslationDist_eq a]
    obtain l | l := lt_or_ge (2 * b) |Z.pos x|
    · rw [(w.mul _).integral_far l]; simp [mul_comm]
    · simp [ϑ, φ.one_of_mem_closedBall (x := Z.pos x) (by simp [φ]; grind), Real.exp_neg, half]; ring
  have q := flowTestFunctions.conv (flowTestFunctions.transpose t) t
  have n := (add_mem_cancel_right q).1 (e ▸ Submodule.smul_mem _ _ m)
  have lo : 0 ≤ ϑ * meanSquareTranslationDist (half * χ) := mul_nonneg p (wobble_nonneg _)
  have hi : ϑ * meanSquareTranslationDist (half * χ) ≤ (4 * square (half * χ)) • ϑ := fun x => (mul_le_mul_of_nonneg_left (wobble_le a x) (p x)).trans_eq (mul_comm ..)
  have h1 := mass_mono (flowTestFunctions.isBdd n) ((flowTestFunctions.isBdd m).smul _) hi
  have h2 := comass_mono (flowTestFunctions.isBdd n) ((flowTestFunctions.isBdd m).smul _) hi
  have h3 := S.isTrace.add n q
  simp only [e, mass_smul, comass_smul, τ_smul] at h1 h2 h3
  have s := square_nonneg (half * χ)
  refine ⟨n, abs_le.2 ⟨?_, ?_⟩⟩ <;> rw [weil, traceSq]
  · linarith [mul_le_mul_of_nonneg_left (neg_abs_le (S.τ ϑ)) s]
  · linarith [mul_le_mul_of_nonneg_left (le_abs_self (S.τ ϑ)) s, mass_nonneg lo, comass_nonneg lo]

theorem smoothed (S : Spectrum Z) (b : ℝ) : ∃ ϑ ∈ flowTestFunctions Z, 0 ≤ ϑ ∧ 0 < ϑ 1 ∧ ∃ C ≥ 0, ∀ α, IsBdd α → Within b α → ∀ β ∈ flowTestFunctions Z, IsPeak β →
    ϑ * meanSquareTranslationDist (half * conv β α) ∈ flowTestFunctions Z ∧ |2 * traceSq S.τ (conv β α) - weil S (ϑ * meanSquareTranslationDist (half * conv β α))| ≤ C * square α := by
  obtain ⟨ϑ, m, p, o, C, c, h⟩ := traceSq_near S (1 + b)
  obtain ⟨D, d, l⟩ := half_le Z b 0
  refine ⟨ϑ, m, p, o, C * D, by positivity, fun α a w β t k => (h _ (flowTestFunctions.conv_bdd t a) (k.within.conv w)).imp_right fun e => ?_⟩
  grw [e, half_conv, square_conv (bdd_half a) k, (l α a w).1, mul_assoc]

variable [l : Linear Z]

open scoped Matrix.Norms.Frobenius in
theorem lipschitz_test (a : A ∈ flowTestFunctions Z) : ∃ K, ∀ x y, |A x - A y| ≤ K * dist x y := by
  induction a using flowTestFunctions.induction with
  | add A B _ _ a b =>
    obtain ⟨K, a⟩ := a
    obtain ⟨L, b⟩ := b
    exact ⟨K + L, fun x y => by grw [add_mul, ← a, ← b, ← abs_add_le, sub_add_sub_comm]; rfl⟩
  | gen φ p d k m =>
    obtain ⟨P, u⟩ := polys.bdd m
    obtain ⟨F, v⟩ := k.exists_bound_of_continuous d.continuous
    obtain ⟨K, lip⟩ := d.lipschitzWith_of_hasCompactSupport k (by simp)
    obtain ⟨σ, M, rfl⟩ := m
    obtain ⟨C, c, -, h⟩ := Linear.lipschitz σ.hom σ.continuous
    refine ⟨K * P + F * (‖M‖ * C), fun x y => ?_⟩
    have h1 : ‖φ (Z.pos x) - φ (Z.pos y)‖ ≤ K * dist x y := lip.dist_le_mul_of_le (Z.abs_pos_sub_le x y)
    have h2 : ‖(σ.coeff M x - σ.coeff M y).re‖ ≤ ‖M‖ * (C * dist x y) := by
      grw [Real.norm_eq_abs, Complex.abs_re_le_norm, URep.coeff, URep.coeff, ← Matrix.trace_sub, ← mul_sub, norm_trace_mul_le, ← Linear.dist_phase_le]
      gcongr
      simpa using h 0 (Z.phase x) (Z.phase y)
    convert norm_add_le_of_le (norm_mul_le_of_le (a₂ := (σ.coeff M x).re) h1 ((Complex.abs_re_le_norm _).trans (u x)))
      (norm_mul_le_of_le (v (Z.pos y)) h2) using 1
    · exact congrArg abs (by simp; ring)
    · ring

theorem exists_quadratic (a : A ∈ flowTestFunctions Z) (p : 0 ≤ A) : ∃ ρ ∈ flowTestFunctions Z, 0 ≤ ρ ∧ ρ 1 = 0 ∧ ∀ x, dist x 1 ^ 2 * A x ≤ ρ x := by
  let σ : URep Z := ⟨Fin l.d, (Submonoid.subtype _).comp l.π.toMonoidHom, continuous_subtype_val.comp l.π.continuous, by simp, by simp [l.π_real]⟩
  have m (i j) : (fun z => (l.π z).1 i j - (l.π 1).1 i j) ∈ polys Z := sub_mem (σ.entry_mem i j) (algebraMap_mem _ ((l.π 1).1 i j))
  have t : (fun z => (Z.pos z ^ 2 + ∑ i, ∑ j, ‖(l.π z).1 i j - (l.π 1).1 i j‖ ^ 2) * A z) ∈ flowTestFunctions Z := by
    convert add_mem (flowTestFunctions.smooth_mul (φ := (· ^ 2)) a (by fun_prop))
      (flowTestFunctions.poly_mul a (sum_mem (t := .univ) fun i _ => sum_mem (t := .univ) fun j _ => mul_mem (m i j) (star_mem (m i j)))) using 2
    simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.sq_norm, add_mul]
  refine ⟨_, t, fun x => mul_nonneg (by positivity) (p x), by simp, fun x => mul_le_mul_of_nonneg_right ?_ (p x)⟩
  rw [l.dist_eq, max_def]
  split_ifs
  · rw [Real.sq_sqrt (by positivity)]; exact le_add_of_nonneg_left (sq_nonneg _)
  · exact le_add_of_le_of_nonneg (by simp) (by positivity)

theorem energy_le_of_weil (g : S.Gives 𝓔) (b : ℝ) : ∃ ϑ ∈ flowTestFunctions Z, 0 ≤ ϑ ∧ ∃ C ≥ 0, ∀ α c, IsOpenProfile α → Within b α →
    (∀ N ∈ flowTestFunctions Z, N 1 = 0 → (∃ K, ∀ z, |N z| ≤ K * dist z 1 ^ 2) → (∀ x, N x ≤ ϑ x * (meanSquareTranslationDist α x + dist x 1 ^ 2 * square α)) → weil S N ≤ c) →
      𝓔.Fin α ∧ 𝓔.E α ≤ (C * square α + c) / 2 := by
  obtain ⟨ϑ, m, p, -, C, c, h⟩ := smoothed S b
  obtain ⟨b', s⟩ := exists_within (flowTestFunctions.compact m)
  obtain ⟨T, top⟩ := (flowTestFunctions.isBdd m).bdd
  obtain ⟨D, d, l⟩ := half_le Z b b'
  obtain ⟨L, -, lip⟩ := meanSquareTranslationDist_lipschitz Z (1 + b)
  refine ⟨D • ϑ, Submodule.smul_mem _ _ m, smul_nonneg d.le p, C, c, fun α c a w H => energy_le_of_conv g a fun β t k => ?_⟩
  replace a := a.isBdd
  obtain ⟨n, e⟩ := h α a w β t k
  obtain ⟨K, u⟩ := lipschitz_test (A := half * conv β α) (flowTestFunctions.smooth_mul (φ := fun t => Real.exp (t / 2)) (flowTestFunctions.conv_bdd t a) (by fun_prop))
  suffices weil S (ϑ * meanSquareTranslationDist (half * conv β α)) ≤ c by linarith [le_of_abs_le e]
  refine H _ n (by simp) ⟨T * (L * K ^ 2), fun x => ?_⟩ fun x => ?_
  · rw [mul_assoc]
    exact norm_mul_le_of_le (a₁ := ϑ x) (top x) ((Real.norm_of_nonneg (wobble_nonneg ..)).trans_le (lip _ K ((k.within.conv w).mul _) u x))
  by_cases e : ϑ x = 0
  · simp [e]
  exact (mul_le_mul_of_nonneg_left ((meanSquareTranslationDist_conv a x k).trans ((l α a w).2 x (s x e))) (p x)).trans_eq (by simp; ring)

end FiniteCoverTheory.Diffusion.Levy
