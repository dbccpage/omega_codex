import Gln.ForMathlib.Complex.Holomorphic.Extension
import Gln.ForMathlib.LaurentSeries.Basic
import Gln.ForMathlib.CommutativeAlgebra.IntegralExtension.Basic
import Gln.ForMathlib.PowerSeries.Adic
later_mathlib

open Metric Set Filter Topology
open scoped LaurentSeries

noncomputable section

namespace LaurentSeries

variable {r : ℝ} {f g : ℂ⸨X⸩} {s : ℂ}

theorem hasSum_coeff_single_mul_zpow (k : ℤ) (c s : ℂ) :
    HasSum (fun n : ℤ ↦ (HahnSeries.single k c).coeff n * s ^ n) (c * s ^ k) := by
  simpa using hasSum_single (f := fun n : ℤ ↦ (HahnSeries.single k c).coeff n * s ^ n) k
    fun n hn ↦ by simp [hn]

theorem hasSum_coeff_mul_zpow_iff_nat {m : ℤ} (hf : ∀ n < m, f.coeff n = 0) {a : ℂ} :
    HasSum (fun n : ℤ ↦ f.coeff n * s ^ n) a ↔
      HasSum (fun n : ℕ ↦ f.coeff (m + n) * s ^ (m + n)) a := by
  have shift : Function.Injective fun n : ℕ ↦ m + n := fun k l eq ↦ by simpa using eq
  refine (shift.hasSum_iff fun n hn ↦ ?_).symm
  rw [hf n (not_le.mp fun le ↦ hn ⟨(n - m).toNat, by grind⟩), zero_mul]

theorem hasSum_coeff_mul_mul_zpow {a b : ℂ} (hs : s ≠ 0)
    (hf : HasSum (fun n : ℤ ↦ f.coeff n * s ^ n) a)
    (hg : HasSum (fun n : ℤ ↦ g.coeff n * s ^ n) b) :
    HasSum (fun n : ℤ ↦ (f * g).coeff n * s ^ n) (a * b) := by
  have summable := summable_mul_of_summable_norm hf.summable.norm hg.summable.norm
  have double := hf.mul hg summable
  let shear := (Equiv.prodComm ℤ ℤ).trans (.prodShear (.refl ℤ) .subRight)
  refine (shear.hasSum_iff.2 double).prod_fiberwise fun n ↦ ?_
  have low (y : ℂ⸨X⸩) : ∀ l < y.order, y.coeff l = 0 := fun _ ↦ HahnSeries.coeff_eq_zero_of_lt_order
  have finite : HasSum (fun l ↦ f.coeff l * g.coeff (n - l)) ((f * g).coeff n) := by
    rw [coeff_mul_eq_sum_Icc (low f) (low g)]
    exact hasSum_sum_of_ne_finset_zero (by grind)
  refine (finite.mul_right (s ^ n)).congr_fun fun l ↦ ?_
  simp [shear, zpow_sub₀ hs, field]

def convergent (r : ℝ) : Subalgebra ℂ ℂ⸨X⸩ where
  carrier := {f | ∀ s ∈ ball (0 : ℂ) r \ {0}, Summable fun n : ℤ ↦ f.coeff n * s ^ n}
  mul_mem' hf hg s hs := (hasSum_coeff_mul_mul_zpow hs.2 (hf s hs).hasSum (hg s hs).hasSum).summable
  add_mem' hf hg s hs := by simpa [add_mul] using (hf s hs).add (hg s hs)
  algebraMap_mem' c s _ := by
    rw [algebraMap_apply]
    exact (hasSum_coeff_single_mul_zpow 0 c s).summable

theorem summable_norm_coeff_mul_zpow (hf : f ∈ convergent r) {ρ : ℝ} (pos : 0 < ρ) (lt : ρ < r) :
    Summable fun n : ℤ ↦ ‖f.coeff n‖ * ρ ^ n := by
  simpa [abs_of_pos pos] using (hf ρ (by simpa [abs_of_pos pos, pos.ne'])).norm

def eval (f : ℂ⸨X⸩) (s : ℂ) : ℂ := ∑' n : ℤ, f.coeff n * s ^ n

theorem hasSum_eval (hf : f ∈ convergent r) (hs : s ∈ ball 0 r \ {0}) :
    HasSum (fun n : ℤ ↦ f.coeff n * s ^ n) (f.eval s) :=
  (hf s hs).hasSum

@[simp]
theorem eval_single (k : ℤ) (c s : ℂ) : eval (HahnSeries.single k c) s = c * s ^ k :=
  (hasSum_coeff_single_mul_zpow k c s).tsum_eq

@[simp]
theorem eval_zero_right (f : ℂ⸨X⸩) : f.eval 0 = f.coeff 0 := by
  rw [eval, tsum_eq_single 0 fun n hn ↦ by simp [zero_zpow n hn], zpow_zero, mul_one]

theorem eval_mul (hf : f ∈ convergent r) (hg : g ∈ convergent r) (hs : s ∈ ball 0 r \ {0}) :
    (f * g).eval s = f.eval s * g.eval s :=
  (hasSum_coeff_mul_mul_zpow hs.2 (hasSum_eval hf hs) (hasSum_eval hg hs)).tsum_eq

def evalHom (hs : s ∈ ball 0 r \ {0}) : convergent r →ₐ[ℂ] ℂ where
  toFun f := f.1.eval s
  map_one' := by simpa using eval_single 0 1 s
  map_mul' f g := eval_mul f.2 g.2 hs
  map_zero' := by simp [eval]
  map_add' f g := by simpa [eval, add_mul] using (f.2 s hs).tsum_add (g.2 s hs)
  commutes' c := by simp [algebraMap_apply]

open AddCircle MeasureTheory in
theorem norm_coeff_mul_le {M : ℝ} (le : ∀ w ∈ sphere (0 : ℂ) ‖s‖,
    ∃ a, HasSum (fun n : ℤ ↦ f.coeff n * w ^ n) a ∧ ‖a‖ ≤ M) (n : ℤ) : ‖f.coeff n * s ^ n‖ ≤ M := by
  let a (m : ℤ) := f.coeff m * s ^ m
  choose g sum bound using fun u : AddCircle (1 : ℝ) ↦ le (s * fourier 1 u) (by simp)
  let term (m : ℤ) (u : AddCircle (1 : ℝ)) := fourier (-n) u • a m • fourier m u
  have pointwise (u) : ∑' m, term m u = fourier (-n) u • g u := by
    simpa [term, a, mul_zpow, mul_assoc, toCircle_zsmul] using
      ((sum u).const_smul (fourier (-n) u)).tsum_eq
  have integrable (m) : Integrable (term m) haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have termwise := hasSum_integral_of_summable_integral_norm integrable
    (by simpa [term, a] using (sum 0).summable.norm)
  have orthonormal (m) : ∫ u, term m u ∂haarAddCircle = if m = n then a n else 0 := by
    refine (fourierCoeff.const_smul _ (a m) n).trans ?_
    simp +contextual [fourierCoeff_fourier, Pi.single_apply, eq_comm]
  simp only [pointwise, orthonormal] at termwise
  calc ‖a n‖ = ‖∫ u, fourier (-n) u • g u ∂haarAddCircle‖ := by
        rw [termwise.unique (hasSum_ite_eq n _)]
    _ ≤ M * haarAddCircle.real univ :=
        norm_integral_le_of_norm_le_const (.of_forall fun u ↦ by simpa using bound u)
    _ = M := by simp

theorem differentiableAt_eval_and_hasSum_deriv (hf : f ∈ convergent r) (hs : s ∈ ball 0 r \ {0}) :
    DifferentiableAt ℂ f.eval s ∧
      HasSum (fun n : ℤ ↦ (derivative ℂ f).coeff n * s ^ n) (deriv f.eval s) := by
  obtain ⟨ρ, ρ_pos, ρ_lt⟩ := exists_between (norm_pos_iff.mpr hs.2)
  obtain ⟨σ, lt_σ, σ_lt⟩ := exists_between (mem_ball_zero_iff.mp hs.1)
  let U : Set ℂ := (‖·‖) ⁻¹' Ioo ρ σ
  have differentiable (n : ℤ) : DifferentiableOn ℂ (fun t ↦ f.coeff n * t ^ n) U :=
    (differentiableOn_zpow n U (.inl (by simp [U, ρ_pos.le]))).const_mul _
  have term_le (n : ℤ) (t : ℂ) (ht : t ∈ U) :
      ‖f.coeff n * t ^ n‖ ≤ ‖f.coeff n‖ * ρ ^ n + ‖f.coeff n‖ * σ ^ n := by
    have σ_pos : 0 < σ := by linarith
    rw [norm_mul, norm_zpow, ← mul_add]
    gcongr
    calc ‖t‖ ^ n ≤ max (ρ ^ n) (σ ^ n) :=
          (convexOn_zpow n).le_max_of_mem_Icc ρ_pos σ_pos (Ioo_subset_Icc_self ht)
      _ ≤ ρ ^ n + σ ^ n := max_le_add_of_nonneg (by positivity) (by positivity)
  have majorant : Summable fun n : ℤ ↦ ‖f.coeff n‖ * ρ ^ n + ‖f.coeff n‖ * σ ^ n :=
    (summable_norm_coeff_mul_zpow hf ρ_pos (by linarith)).add
      (summable_norm_coeff_mul_zpow hf (by linarith) σ_lt)
  have isOpen : IsOpen U := isOpen_Ioo.preimage continuous_norm
  have termwise : HasSum (fun n : ℤ ↦ deriv (fun t ↦ f.coeff n * t ^ n) s) (deriv f.eval s) :=
    Complex.hasSum_deriv_of_summable_norm majorant differentiable isOpen term_le ⟨ρ_lt, lt_σ⟩
  refine ⟨(Complex.differentiableOn_tsum_of_summable_norm majorant differentiable isOpen
    term_le).differentiableAt (isOpen.mem_nhds ⟨ρ_lt, lt_σ⟩), ?_⟩
  refine ((Equiv.addRight 1).hasSum_iff.mpr termwise).congr_fun fun n ↦ ?_
  simp [deriv_zpow, mul_assoc, mul_left_comm]

theorem derivative_mem_convergent (hf : f ∈ convergent r) : derivative ℂ f ∈ convergent r :=
  fun _ hs ↦ (differentiableAt_eval_and_hasSum_deriv hf hs).2.summable

theorem hasDerivAt_eval (hf : f ∈ convergent r) (hs : s ∈ ball 0 r \ {0}) :
    HasDerivAt f.eval ((derivative ℂ f).eval s) s := by
  obtain ⟨differentiable, termwise⟩ := differentiableAt_eval_and_hasSum_deriv hf hs
  exact differentiable.hasDerivAt.congr_deriv termwise.tsum_eq.symm

theorem analyticOnNhd_eval (hf : f ∈ convergent r) : AnalyticOnNhd ℂ f.eval (ball 0 r \ {0}) :=
  DifferentiableOn.analyticOnNhd (fun _ hs ↦
    (differentiableAt_eval_and_hasSum_deriv hf hs).1.differentiableWithinAt)
    (isOpen_ball.sdiff isClosed_singleton)

theorem differentiableOn_eval_of_coeff_neg_eq_zero (hf : f ∈ convergent r)
    (coeff_neg : ∀ n < 0, f.coeff n = 0) :
    DifferentiableOn ℂ f.eval (ball 0 r) := by
  refine fun s hs ↦ DifferentiableAt.differentiableWithinAt ?_
  obtain ne_zero | rfl := ne_or_eq s 0
  · exact (differentiableAt_eval_and_hasSum_deriv hf ⟨hs, ne_zero⟩).1
  refine (hasFPowerSeriesAt_iff (p := .ofScalars ℂ fun n : ℕ ↦ f.coeff n)).2 ?_ |>.differentiableAt
  filter_upwards [isOpen_ball.mem_nhds hs] with t ht
  obtain rfl | ne_zero := eq_or_ne t 0
  · simpa using hasSum_single (f := fun n : ℕ ↦ 0 ^ n * f.coeff n) 0 fun n hn ↦ by simp [hn]
  · simpa [mul_comm] using (hasSum_coeff_mul_zpow_iff_nat coeff_neg).1
      (hasSum_eval hf ⟨ht, ne_zero⟩)

end LaurentSeries
