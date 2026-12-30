import Gln.ForMathlib.Analysis.Fourier.GaussianSum
import Gln.ForMathlib.Analysis.Fourier.Torus
later_mathlib

open Matrix MeasureTheory TorusFourier
open scoped FourierTransform

namespace Real

variable {ι : Type*} [Fintype ι]

theorem poisson_summation {f : (ι → ℝ) → ℂ} (hf : Continuous f) (integrable : Integrable f)
    (majorant : ∀ R, ∃ b : (ι → ℤ) → ℝ, Summable b ∧
      ∀ (n : ι → ℤ) (x : ι → ℝ), ‖x‖ ≤ R → ‖f fun i ↦ x i + n i‖ ≤ b n) {g : (ι → ℤ) → ℂ}
    (transform : ∀ m : ι → ℤ, ∫ x : ι → ℝ, 𝐞 (-∑ i, m i * x i) * f x = g m)
    (summable : Summable g) (a : ι → ℝ) :
    HasSum (fun m ↦ g m * 𝐞 (∑ i, m i * a i)) (∑' n : ι → ℤ, f fun i ↦ a i + n i) := by
  let F (x : ι → ℝ) := ∑' n : ι → ℤ, f fun i ↦ x i + n i
  have periodic : IsPeriodic F := fun m x ↦ by
    simpa [F, add_assoc] using (Equiv.addLeft m).tsum_eq fun n ↦ f fun i ↦ x i + n i
  have continuous : Continuous F := continuous_iff_continuousAt.2 fun x ↦ by
    obtain ⟨b, hb, le⟩ := majorant (‖x‖ + 1)
    have ball : Metric.closedBall 0 (‖x‖ + 1) ∈ nhds x :=
      Metric.closedBall_mem_nhds_of_mem (by simp)
    exact (continuousOn_tsum (fun n ↦ by fun_prop) hb (by simpa using le)).continuousAt ball
  obtain rfl : coeff F = g := funext fun m ↦ by
    have character (x : ι → ℝ) (n : ι → ℤ) :
        (𝐞 (-∑ i, m i * (x i + n i)) : ℂ) = 𝐞 (-∑ i, m i * x i) := isPeriodic_fourierChar m n x
    have twisted : Integrable fun x : ι → ℝ ↦ 𝐞 (-∑ i, m i * x i) * f x :=
      integrable.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop)) (c := 1) (by simp)
    rw [← transform, ← integral_cube_tsum_translate twisted]
    simp only [F, coeff, character, tsum_mul_left]
  exact periodic.hasSum_coeff continuous summable a

noncomputable def standardGaussian (x : ι → ℝ) : ℝ := exp (-π * ∑ i, x i ^ 2)

local notation "G" => standardGaussian

@[simp] theorem standardGaussian_zero : G (0 : ι → ℝ) = 1 := by
  simp [standardGaussian]

@[simp] theorem abs_standardGaussian (x : ι → ℝ) : |G x| = G x := abs_exp _

variable [DecidableEq ι] {M M' : Matrix ι ι ℝ} (dual : M * M'ᵀ = 1)
include dual

theorem integral_fourierChar_mul_standardGaussian (y : ι → ℝ) :
    ∫ x, 𝐞 (-∑ i, y i * x i) * (G (x ᵥ* M) : ℂ) = |M.det⁻¹| * G (y ᵥ* M') := by
  have pairing (x : ι → ℝ) : ∑ i, y i * x i = ∑ i, (y ᵥ* M') i * (x ᵥ* M) i :=
    calc y ⬝ᵥ x = y ⬝ᵥ (M * M'ᵀ)ᵀ *ᵥ x := by simp [dual]
      _ = y ᵥ* M' ⬝ᵥ x ᵥ* M := by simp [← mulVec_transpose M, dotProduct_mulVec]
  let c (i) : ℂ := -2 * π * .I * (y ᵥ* M') i
  let h (v : ι → ℝ) := Complex.exp (-π * ∑ i, (v i : ℂ) ^ 2 + ∑ i, c i * v i)
  calc _ = ∫ x, h (Mᵀ *ᵥ x) := by
        simp [standardGaussian, fourierChar_apply, pairing, h, c, mulVec_transpose,
          ← Complex.exp_add, Finset.mul_sum, add_comm, mul_comm, mul_left_comm, mul_assoc]
    _ = |M.det⁻¹| * Complex.exp ((∑ i, c i ^ 2) / (4 * π)) := by
        rw [integral_comp_mulVec (by simpa using det_ne_zero_of_right_inverse dual) (by fun_prop),
          GaussianFourier.integral_cexp_neg_mul_sum_add pi_pos]
        simp
    _ = _ := by
        simp only [standardGaussian, c, mul_pow, ← Finset.mul_sum, Complex.I_sq]
        push_cast
        congr 2
        field

theorem exists_summable_standardGaussian_le (R : ℝ) : ∃ b : (ι → ℤ) → ℝ, Summable b ∧
    ∀ (n : ι → ℤ) (x : ι → ℝ), ‖x‖ ≤ R → G ((fun i ↦ x i + n i) ᵥ* M) ≤ b n := by
  have posDef : (M * Mᴴ).PosDef :=
    .mul_conjTranspose_self M (vecMul_injective_of_isUnit (.of_mul_eq_one _ dual))
  obtain ⟨s, pos, long⟩ : ∃ s > 0, ∀ v : ι → ℝ, s * ∑ i, v i ^ 2 ≤ ∑ i, (v ᵥ* M) i ^ 2 := by
    simpa [← mulVec_mulVec, dotProduct_mulVec _ M, mulVec_transpose, sq] using!
      posDef.exists_pos_mul_dotProduct_self_le
  obtain ⟨b, hb, -, le⟩ := exists_summable_gaussian_translate_le (ι := ι) pos 0 R
  refine ⟨b, hb, fun n x hx ↦ ?_⟩
  calc _ ≤ exp (-(π * s * ∑ i, (x i + n i) ^ 2)) := by
        grw [standardGaussian, neg_mul, ← long, mul_assoc]
    _ ≤ b n := by simpa using le n x hx

theorem summable_standardGaussian (x : ι → ℝ) :
    Summable fun n : ι → ℤ ↦ G ((fun i ↦ x i + n i) ᵥ* M) :=
  let ⟨_, hb, le⟩ := exists_summable_standardGaussian_le dual ‖x‖
  hb.of_nonneg_of_le (fun _ ↦ exp_nonneg _) (le · x le_rfl)

theorem exists_hasSum_standardGaussian (a : ι → ℝ) :
    ∃ S R : ℝ, HasSum (fun n : ι → ℤ ↦ G ((fun i ↦ a i + n i) ᵥ* M)) S ∧
      HasSum (fun n : ι → ℤ ↦ G ((fun i ↦ n i) ᵥ* M')) R ∧ |(|M.det| * S - 1)| ≤ R - 1 := by
  obtain ⟨S, hS⟩ := summable_standardGaussian dual a
  obtain ⟨R, hR⟩ : Summable fun n : ι → ℤ ↦ G ((fun i ↦ n i) ᵥ* M') := by
    simpa using summable_standardGaussian (M' := M) (by simpa using congr($dualᵀ)) 0
  let f (x : ι → ℝ) : ℂ := G (x ᵥ* M)
  have det_ne : M.det ≠ 0 := det_ne_zero_of_right_inverse dual
  have transform := integral_fourierChar_mul_standardGaussian dual
  have total : ∫ x, f x = |M.det⁻¹| := by simpa using transform 0
  have poisson := poisson_summation (f := f) (by fun_prop [standardGaussian])
    (integrable := .of_integral_ne_zero (by simp [total, det_ne]))
    (majorant := by simpa [f] using exists_summable_standardGaussian_le dual)
    (transform := fun _ ↦ transform _) (summable := .mul_left _ (mod_cast hR.summable)) a
  let t (m : ι → ℤ) : ℂ := G ((fun i ↦ m i) ᵥ* M') * 𝐞 (∑ i, m i * a i)
  have series : HasSum t (|M.det| * S) := by
    simpa [t, f, ← Complex.ofReal_tsum, hS.tsum_eq, ← mul_assoc, det_ne] using
      poisson.mul_left (↑|M.det|)
  have norms : HasSum (‖t ·‖) R := by simpa [t] using hR
  have rest : ‖|M.det| * S - t 0‖ ≤ R - ‖t 0‖ :=
    (hasSum_ite_sub_hasSum series 0).norm_le_of_bounded (hasSum_ite_sub_hasSum norms 0)
      fun m ↦ by split_ifs <;> simp
  have origin : t 0 = 1 := by simp [t, ← Pi.zero_def]
  rw [origin, norm_one] at rest
  exact ⟨S, R, hS, hR, mod_cast rest⟩

end Real
