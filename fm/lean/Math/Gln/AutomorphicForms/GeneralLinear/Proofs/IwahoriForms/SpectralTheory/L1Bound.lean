import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.EigenvectorApproximation

open MeasureTheory Filter Complex
open scoped Classical ComplexConjugate BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.SymmetricOperatorParseval

variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

def ip (f g : X →ᵇ ℂ) : ℂ := ∫ x, f x * conj (g x) ∂μ

theorem int_mul (f g : X →ᵇ ℂ) : Integrable (fun x => f x * conj (g x)) μ := (f * star g).integrable μ

theorem boundedInner_add_left (f g h : X →ᵇ ℂ) : ip μ (f + g) h = ip μ f h + ip μ g h := by
  simp only [ip, BoundedContinuousFunction.coe_add, Pi.add_apply, add_mul]
  exact integral_add (int_mul μ f h) (int_mul μ g h)

theorem boundedInner_smul_left (c : ℂ) (f h : X →ᵇ ℂ) : ip μ (c • f) h = c * ip μ f h := by
  simp only [ip, BoundedContinuousFunction.coe_smul, smul_eq_mul, mul_assoc]
  exact integral_const_mul _ _

theorem boundedInner_conj_symm (f g : X →ᵇ ℂ) : ip μ g f = conj (ip μ f g) := by
  rw [ip, ip, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [mul_comm]

theorem boundedInner_add_right (f g h : X →ᵇ ℂ) : ip μ f (g + h) = ip μ f g + ip μ f h := by
  rw [boundedInner_conj_symm μ (g + h) f, boundedInner_add_left, map_add, ← boundedInner_conj_symm, ← boundedInner_conj_symm]

theorem boundedInner_smul_right (c : ℂ) (f h : X →ᵇ ℂ) : ip μ f (c • h) = conj c * ip μ f h := by
  rw [boundedInner_conj_symm μ (c • h) f, boundedInner_smul_left, map_mul, ← boundedInner_conj_symm]

theorem boundedInner_zero_left (h : X →ᵇ ℂ) : ip μ 0 h = 0 := by simp [ip]
theorem boundedInner_zero_right (h : X →ᵇ ℂ) : ip μ h 0 = 0 := by simp [ip]

theorem boundedInner_neg_right (f h : X →ᵇ ℂ) : ip μ f (-h) = -ip μ f h := by
  have := boundedInner_smul_right μ (-1) f h; simpa using this

theorem boundedInner_sub_right (f g h : X →ᵇ ℂ) : ip μ f (g - h) = ip μ f g - ip μ f h := by
  rw [sub_eq_add_neg, boundedInner_add_right, boundedInner_neg_right, sub_eq_add_neg]

theorem boundedInner_sub_left (f g h : X →ᵇ ℂ) : ip μ (f - g) h = ip μ f h - ip μ g h := by
  rw [boundedInner_conj_symm μ h (f - g), boundedInner_sub_right, map_sub, ← boundedInner_conj_symm, ← boundedInner_conj_symm]

theorem boundedInner_sum_left {ι : Type} (s : Finset ι) (f : ι → X →ᵇ ℂ) (h : X →ᵇ ℂ) : ip μ (∑ i ∈ s, f i) h = ∑ i ∈ s, ip μ (f i) h := by
  induction s using Finset.induction_on with
  | empty => simp [boundedInner_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, boundedInner_add_left, ih]

theorem boundedInner_sum_right {ι : Type} (s : Finset ι) (f : ι → X →ᵇ ℂ) (h : X →ᵇ ℂ) : ip μ h (∑ i ∈ s, f i) = ∑ i ∈ s, ip μ h (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [boundedInner_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, boundedInner_add_right, ih]

def SquareNormIntegral (f : X →ᵇ ℂ) : ℝ := ∫ x, ‖f x‖ ^ 2 ∂μ

theorem boundedInner_self_eq_squareNormIntegral (f : X →ᵇ ℂ) : ip μ f f = (SquareNormIntegral μ f : ℂ) := by
  rw [ip, SquareNormIntegral, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem zero_le_Nq (f : X →ᵇ ℂ) : 0 ≤ SquareNormIntegral μ f := integral_nonneg fun x => by positivity

theorem int_sq (f : X →ᵇ ℂ) : Integrable (fun x => ‖f x‖ ^ 2) μ := by
  have := (int_mul μ f f).norm
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp [sq]

theorem l1_le (f : X →ᵇ ℂ) (δ : ℝ) (hδ : 0 < δ) : ∫ x, ‖f x‖ ∂μ ≤ (δ * μ.real Set.univ + SquareNormIntegral μ f / δ) / 2 := by
  have h1 : ∀ x, ‖f x‖ ≤ (δ + ‖f x‖ ^ 2 / δ) / 2 := by
    intro x
    have h2 : 0 ≤ (δ - ‖f x‖) ^ 2 := sq_nonneg _
    rw [le_div_iff₀ two_pos, ← sub_nonneg]
    have h3 : δ + ‖f x‖ ^ 2 / δ - ‖f x‖ * 2 = (δ - ‖f x‖) ^ 2 / δ := by field_simp; ring
    rw [h3]; positivity
  have hi : Integrable (fun x => (δ + ‖f x‖ ^ 2 / δ) / 2) μ := ((integrable_const δ).add ((int_sq μ f).div_const δ)).div_const 2
  calc ∫ x, ‖f x‖ ∂μ ≤ ∫ x, (δ + ‖f x‖ ^ 2 / δ) / 2 ∂μ := integral_mono (f.integrable μ).norm hi h1
    _ = (δ * μ.real Set.univ + SquareNormIntegral μ f / δ) / 2 := by
      rw [integral_div, integral_add (integrable_const δ) ((int_sq μ f).div_const δ), integral_const, integral_div, SquareNormIntegral, smul_eq_mul, mul_comm]

theorem l1_sup (f : X →ᵇ ℂ) : ∫ x, ‖f x‖ ∂μ ≤ ‖f‖ * μ.real Set.univ := by
  calc ∫ x, ‖f x‖ ∂μ ≤ ∫ _x, ‖f‖ ∂μ := integral_mono (f.integrable μ).norm (integrable_const _) fun x => f.norm_coe_le_norm x
    _ = ‖f‖ * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]

theorem norm_boundedInner_le (f g : X →ᵇ ℂ) : ‖ip μ f g‖ ≤ ‖f‖ * (‖g‖ * μ.real Set.univ) := by
  calc ‖ip μ f g‖ ≤ ∫ x, ‖f x * conj (g x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _x, ‖f‖ * ‖g‖ ∂μ := integral_mono (int_mul μ f g).norm (integrable_const _) fun x => by
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (f.norm_coe_le_norm x) (g.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _)
    _ = ‖f‖ * (‖g‖ * μ.real Set.univ) := by rw [integral_const, smul_eq_mul]; ring

theorem l1_zero (f : X →ᵇ ℂ) (h : SquareNormIntegral μ f = 0) : ∫ x, ‖f x‖ ∂μ = 0 := by
  have h1 := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) (int_sq μ f)).mp h
  refine integral_eq_zero_of_ae (h1.mono fun x hx => ?_)
  simpa using hx

end GeneralLinearForms.Proofs₂.SymmetricOperatorParseval
