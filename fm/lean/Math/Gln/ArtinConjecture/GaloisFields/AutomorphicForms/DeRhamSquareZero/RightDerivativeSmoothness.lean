import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
set_option autoImplicit false
noncomputable section
open Filter Topology NormedSpace

namespace ArtinGaloisProofs.DerivationBracketCommutator

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem contDiff_exp_banachAlgebra (n : WithTop ℕ∞) : ContDiff ℝ n (exp : 𝔸 → 𝔸) :=
  contDiff_iff_contDiffAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt

theorem hasStrictFDerivAt_exp_zero_refl : HasStrictFDerivAt (exp : 𝔸 → 𝔸)
    ((ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 ≃L[ℝ] 𝔸) : 𝔸 →L[ℝ] 𝔸) 0 := by
  rw [ContinuousLinearEquiv.coe_refl, ← ContinuousLinearMap.one_def]
  exact hasStrictFDerivAt_exp_zero

def lg : 𝔸 → 𝔸 := (hasStrictFDerivAt_exp_zero_refl (𝔸 := 𝔸)).localInverse exp _ 0

theorem eventually_lg_exp_eq : ∀ᶠ A in 𝓝 (0 : 𝔸), lg (exp A) = A := (hasStrictFDerivAt_exp_zero_refl (𝔸 := 𝔸)).eventually_left_inverse

theorem eventually_exp_log_eq_self : ∀ᶠ u in 𝓝 (1 : 𝔸), exp (lg u) = u := by
  have := (hasStrictFDerivAt_exp_zero_refl (𝔸 := 𝔸)).eventually_right_inverse
  rwa [exp_zero] at this

theorem contDiffAt_lg_one : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lg : 𝔸 → 𝔸) 1 := by
  have h := ((contDiff_exp_banachAlgebra (𝔸 := 𝔸) ((⊤ : ℕ∞) : WithTop ℕ∞)).contDiffAt (x := 0)).to_localInverse
    hasStrictFDerivAt_exp_zero_refl.hasFDerivAt (by simp)
  rw [exp_zero] at h
  exact h

theorem hasFDerivAt_lg_one : HasFDerivAt (lg : 𝔸 → 𝔸) (ContinuousLinearMap.id ℝ 𝔸) 1 := by
  have h := (hasStrictFDerivAt_exp_zero_refl (𝔸 := 𝔸)).to_localInverse
  rw [exp_zero] at h
  exact h.hasFDerivAt

theorem fderiv_lg_one : fderiv ℝ (lg : 𝔸 → 𝔸) 1 = ContinuousLinearMap.id ℝ 𝔸 := hasFDerivAt_lg_one.fderiv

theorem eventually_differentiableAt_lg_exp : ∀ᶠ A in 𝓝 (0 : 𝔸), DifferentiableAt ℝ lg (exp A) := by
  have h2 : ∀ᶠ u in 𝓝 (1 : 𝔸), ContDiffAt ℝ 2 lg u := (contDiffAt_lg_one.of_le (by norm_cast)).eventually (by norm_cast)
  have ht : Tendsto (exp : 𝔸 → 𝔸) (𝓝 0) (𝓝 1) := by
    have := ((contDiff_exp_banachAlgebra (𝔸 := 𝔸) 0).continuous).tendsto 0
    rwa [exp_zero] at this
  exact (ht.eventually h2).mono fun A hA => hA.differentiableAt (by norm_num)


theorem exp_add_c {x y : 𝔸} (h : Commute x y) : exp (x + y) = exp x * exp y :=
  exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h
    (by rw [expSeries_radius_eq_top ℝ 𝔸]; exact edist_lt_top _ _)
    (by rw [expSeries_radius_eq_top ℝ 𝔸]; exact edist_lt_top _ _)

theorem exp_neg_mul (A : 𝔸) : exp (-A) * exp A = 1 := by
  rw [← exp_add_c (Commute.neg_left (Commute.refl A)), neg_add_cancel, exp_zero]

theorem exp_cont : Continuous (exp : 𝔸 → 𝔸) := (contDiff_exp_banachAlgebra (𝔸 := 𝔸) 0).continuous

theorem top_add_one : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact le_of_eq rfl

theorem core_smooth {X : Type} (Φ : X → 𝔸 → ℂ) (act : X → 𝔸 → X)
    (hΦ : ∀ y, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Φ y))
    (hact : ∀ x A₀, ∀ᶠ p : 𝔸 × 𝔸 in 𝓝 (A₀, 0),
      Φ (act x p.1) p.2 = Φ (act x A₀) (lg (exp (-A₀) * exp p.1 * exp p.2)))
    (x : X) (V : 𝔸) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun A => fderiv ℝ (Φ (act x A)) 0 V) := by
  refine contDiff_iff_contDiffAt.2 fun A₀ => ?_
  set H : 𝔸 → 𝔸 → ℂ := fun A B => Φ (act x A₀) (lg (exp (-A₀) * exp A * exp B)) with hH
  have hpt : exp (-A₀) * exp A₀ * exp (0 : 𝔸) = 1 := by
    rw [exp_zero, mul_one, exp_neg_mul]
  have hin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : 𝔸 × 𝔸 => exp (-A₀) * exp p.1 * exp p.2) :=
    (contDiff_const.mul ((contDiff_exp_banachAlgebra _).comp contDiff_fst)).mul ((contDiff_exp_banachAlgebra _).comp contDiff_snd)
  have hHc : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry H) (A₀, (fun _ : 𝔸 => (0 : 𝔸)) A₀) := by
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : 𝔸 × 𝔸 => lg (exp (-A₀) * exp p.1 * exp p.2)) (A₀, 0) :=
      have hl : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) lg (exp (-A₀) * exp A₀ * exp (0 : 𝔸)) := by
        rw [hpt]; exact contDiffAt_lg_one
      hl.comp (A₀, (0 : 𝔸)) hin.contDiffAt
    exact (hΦ (act x A₀)).contDiffAt.comp (A₀, (0 : 𝔸)) h1
  have hD : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun A => fderiv ℝ (H A) ((fun _ : 𝔸 => (0 : 𝔸)) A)) A₀ :=
    ContDiffAt.fderiv hHc contDiffAt_const top_add_one
  have hD' := hD.clm_apply (contDiffAt_const (c := V))
  refine hD'.congr_of_eventuallyEq ?_
  have hc := hact x A₀
  rw [nhds_prod_eq] at hc
  filter_upwards [hc.curry] with A hA
  show (fderiv ℝ (Φ (act x A)) 0) V = (fderiv ℝ (H A) 0) V
  rw [Filter.EventuallyEq.fderiv_eq hA]

end ArtinGaloisProofs.DerivationBracketCommutator
