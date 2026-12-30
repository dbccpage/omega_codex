import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EisensteinSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.SchwartzIntegrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.AlmostEverywhereNonzero

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DominatedFamilyIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.L_j35

variable {n : ℕ}

theorem measurable_toUnit : Measurable (uf : Mx n ℝ → GL (Fin n) ℝ) := by
  have e : (uf : Mx n ℝ → GL (Fin n) ℝ) = {y : Mx n ℝ | IsUnit (of y)}.piecewise uf (fun _ => 1) := by
    funext y
    by_cases h : IsUnit (of y)
    · simp [Set.piecewise, h]
    · simp [Set.piecewise, h, uf]
  rw [e]
  exact ContinuousOn.measurable_piecewise (fun y hy => (continuousAt_toUnit y hy).continuousWithinAt) continuousOn_const unit_open.measurableSet

theorem extendZero_eq_ite (F : GL (Fin n) ℝ → ℂ) (y : Mx n ℝ) : ex0 F y = if IsUnit (of y) then F (uf y) else 0 := by
  unfold ex0 uf
  by_cases h : IsUnit (of y) <;> simp [h]

theorem swap {X : Type} [MeasurableSpace X] (ν : Measure X) [SFinite ν] (u : X → GL (Fin n) ℝ → ℂ) (V : X → ℝ) (H : GL (Fin n) ℝ → ℝ)
    (T : GL (Fin n) ℝ → ℂ) (hT : Continuous T) (hu : ∀ x, Continuous (u x)) (hm : ∀ y, Measurable fun x => u x y)
    (hV0 : ∀ x, 0 ≤ V x) (hb : ∀ x y, ‖u x y‖ ≤ V x * H y) (hV : Integrable V ν) (hI : IGc volume (fun y => T y * (H y : ℂ))) :
    GeneralLinearIntegral volume (fun y => T y * ∫ x, u x y ∂ν) = ∫ x, GeneralLinearIntegral volume (fun y => T y * u x y) ∂ν := by
  have := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.haar (𝕜 := ℝ) (n := n) volume
  unfold GeneralLinearIntegral
  unfold IGc at hI
  have hD : Measurable fun y : Mx n ℝ => ((md (of y).det : ℝ) : ℂ) ^ n := by
    have : Continuous fun y : Mx n ℝ => ((md (of y).det : ℝ) : ℂ) ^ n := by
      unfold md
      exact (continuous_ofReal.comp ((continuous_norm.comp
        (continuous_id.matrix_det : Continuous fun y : Matrix (Fin n) (Fin n) ℝ => y.det)).pow _)).pow n
    exact this.measurable
  have e1 : ∀ y : Mx n ℝ, ex0 (fun y => T y * ∫ x, u x y ∂ν) y / ((md (of y).det : ℝ) : ℂ) ^ n =
      ∫ x, ex0 (fun y => T y * u x y) y / ((md (of y).det : ℝ) : ℂ) ^ n ∂ν := by
    intro y
    by_cases h : IsUnit (of y)
    · simp only [ex0, dif_pos h]
      rw [integral_div, integral_const_mul]
    · simp [ex0, h]
  simp_rw [e1]
  refine integral_integral_swap ?_
  have hU : Measurable (Function.uncurry fun (y : GL (Fin n) ℝ) (x : X) => u x y) :=
    measurable_uncurry_of_continuous_of_measurable (fun x => hu x) (fun y => hm y)
  refine Integrable.mono' (g := fun z : Mx n ℝ × X => ‖ex0 (fun y => T y * (H y : ℂ)) z.1 / ((md (of z.1).det : ℝ) : ℂ) ^ n‖ * V z.2)
    (hI.norm.mul_prod hV) ?_ (ae_of_all _ fun z => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    have e : (Function.uncurry fun (y : Mx n ℝ) (x : X) => ex0 (fun y => T y * u x y) y / ((md (of y).det : ℝ) : ℂ) ^ n) =
        fun z : Mx n ℝ × X => (if IsUnit (of z.1) then T (uf z.1) * u z.2 (uf z.1) else 0) / ((md (of z.1).det : ℝ) : ℂ) ^ n := by
      funext z
      simp only [Function.uncurry, extendZero_eq_ite]
    rw [e]
    exact (Measurable.ite (unit_open.measurableSet.preimage measurable_fst)
      ((hT.measurable.comp (measurable_toUnit.comp measurable_fst)).mul (hU.comp ((measurable_toUnit.comp measurable_fst).prodMk measurable_snd)))
      measurable_const).div (hD.comp measurable_fst)
  · simp only [Function.uncurry, extendZero_eq_ite]
    by_cases h : IsUnit (of z.1)
    · simp only [if_pos h, norm_div, norm_mul]
      have h1 : ‖u z.2 (uf z.1)‖ ≤ V z.2 * ‖(H (uf z.1) : ℂ)‖ := by
        refine le_trans (hb _ _) (mul_le_mul_of_nonneg_left ?_ (hV0 _))
        rw [Complex.norm_real]; exact le_abs_self _
      calc _ ≤ ‖T (uf z.1)‖ * (V z.2 * ‖(H (uf z.1) : ℂ)‖) / ‖((md (of z.1).det : ℝ) : ℂ) ^ n‖ := by gcongr
        _ = _ := by ring
    · simp only [if_neg h, zero_div, norm_zero, zero_mul, le_refl]

end GeneralLinearForms.Proofs₂.DominatedFamilyIntegral
