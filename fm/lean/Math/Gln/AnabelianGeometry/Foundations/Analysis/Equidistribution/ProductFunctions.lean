import Gln.AnabelianGeometry.Foundations.Analysis.Equidistribution.WeylCriterion
import Gln.AnabelianGeometry.Foundations.Analysis.Equidistribution.Trapezoid

noncomputable section
namespace PadicSections
namespace G
namespace FourierProductLimit

open Finset Filter Topology MeasureTheory UnitAddTorus PadicSections.G.WeylCriterionTorus

variable {t : ℕ} {Om : ℕ → Type} [∀ n, Fintype (Om n)]

lemma mFourier_coe (k : Fin t → ℤ) (x : Fin t → ℝ) :
    mFourier k (fun i => (x i : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)) := by
  show ∏ i, fourier (k i) (x i : UnitAddCircle) = _
  simp only [fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem tendsto_prod (w : ∀ n, Om n → ℝ) (y : ∀ n, Om n → Fin t → ℝ)
    (hw0 : ∀ n o, 0 ≤ w n o) (hw1 : ∀ n, ∑ o, w n o = 1)
    (hk : ∀ k : Fin t → ℤ, k ≠ 0 → Tendsto (fun n => ‖∑ o, (w n o : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (k i : ℝ) * y n o i : ℝ) : ℂ))‖) atTop (𝓝 0))
    (φ : Fin t → C(UnitAddCircle, ℝ)) :
    Tendsto (fun n => ∑ o, w n o * ∏ i, φ i (y n o i)) atTop (𝓝 (∏ i, ∫ z, φ i z)) := by
  let p : ∀ n, Om n → UnitAddTorus (Fin t) := fun n o i => (y n o i : UnitAddCircle)
  let Φ : C(UnitAddTorus (Fin t), ℂ) := ⟨fun z => ((∏ i, φ i (z i) : ℝ) : ℂ), by fun_prop⟩
  have hk' : ∀ k : Fin t → ℤ, k ≠ 0 → Tendsto (fun n => ev w p n (mFourier k)) atTop (𝓝 0) := by
    intro k hk0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine (hk k hk0).congr fun n => ?_
    simp only [ev, p, mFourier_coe]
  have h := tendsto_ev hw0 hw1 hk' Φ
  have hre := (Complex.continuous_re.tendsto _).comp h
  have e1 : ∀ n, (ev w p n Φ).re = ∑ o, w n o * ∏ i, φ i (y n o i) := by
    intro n
    simp only [ev, Φ, p, ContinuousMap.coe_mk]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have e2 : (∫ x, Φ x).re = ∏ i, ∫ z, φ i z := by
    simp only [Φ, ContinuousMap.coe_mk]
    rw [integral_complex_ofReal, Complex.ofReal_re]
    exact integral_fintype_prod_volume_eq_prod (fun i => fun z : UnitAddCircle => φ i z)
  rw [e2] at hre
  exact hre.congr e1

end FourierProductLimit
end G
end PadicSections
