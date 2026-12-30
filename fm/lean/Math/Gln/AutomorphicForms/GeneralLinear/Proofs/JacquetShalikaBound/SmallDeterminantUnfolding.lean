import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetShalikaBound.RealWeightSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaSmallDeterminant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.JacquetShalikaBound

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def rho (σ : ℝ) (x : ℝ) : ℝ≥0∞ := if x < 0 then ENNReal.ofReal (Real.exp (σ * x)) else 0

theorem rho_meas (σ : ℝ) : Measurable (rho σ) := by
  unfold rho
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable) measurable_const

theorem S_nonneg (M : (Ad k)ˣ) (F : (Fin n → EE k) → ℝ) (hF : ∀ x, 0 ≤ F x) (g : G k n) : 0 ≤ S M F g :=
  tsum_nonneg fun _ => Fr_nonneg M F hF _

theorem Iq_eq_ofReal_setIntegral [AdeleTopologyProperties k] (hb : AdeleComponentProperties k) (hbox : St_box) (hsa : St_sa) (hom : OmApi k n) (hchE : CuspidalWhittakerSquareUnfolding) (hn : 0 < n) (φ : AdelicBoundedContinuous k n)
    (hφ : IsCuspidalFunction₂ φ) (M : (Ad k)ˣ) (hM : IsIntegralAdele₂ M.val) (F : (Fin n → EE k) → ℝ) (hF : IsBumpVanishingAtZero F) (σ : ℝ)
    (hI : IntegrableOn (fun g => ((S M F g * ‖φ g‖ ^ 2 * Real.exp (σ * lnd g) : ℝ) : ℂ)) {g | lnd g < 0} (qm k n n)) :
    UnfoldedWhittakerSquareIntegral φ 1 M F {g | lnd g < 0} σ =
      ENNReal.ofReal (∫ g in {g | lnd g < 0}, S M F g * ‖φ g‖ ^ 2 * Real.exp (σ * lnd g) ∂qm k n n) := by
  have hEm : MeasurableSet {g : G k n | lnd g < 0} := measurableSet_lt hom.lnd.1.measurable measurable_const
  have hwm : Measurable (wt M F) := by
    have e : wt M F = fun x => ENNReal.ofReal (Fr M F x) := funext (wt_eq M F)
    rw [e]; exact ENNReal.measurable_ofReal.comp (Fr_cont hb M F hF.sm.continuous).measurable
  have hpos : ∀ g, 0 ≤ S M F g * ‖φ g‖ ^ 2 * Real.exp (σ * lnd g) := fun g =>
    mul_nonneg (mul_nonneg (S_nonneg M F hF.nn g) (sq_nonneg _)) (Real.exp_pos _).le
  have h1 : UnfoldedWhittakerSquareIntegral φ 1 M F {g | lnd g < 0} σ = ∫⁻ g, ‖co 1 0 φ g‖ₑ ^ 2 * wt M F (lastRow₄ g) * rho σ (lnd g) ∂qm k n 0 := by
    unfold UnfoldedWhittakerSquareIntegral
    rw [← lintegral_indicator hEm]
    congr 1; funext g
    by_cases hg : lnd g < 0
    · simp [Set.indicator, rho, hg]
    · simp [Set.indicator, rho, hg]
  rw [h1, hchE k n φ (wt M F) (rho σ) hn hφ hwm (rho_meas σ)]
  have h2 : ∀ g : G k n, ‖φ g‖ₑ ^ 2 * (∑' ξ : NonzeroVector k n, wt M F (ra ξ.1 ᵥ* g.val)) * rho σ (lnd g) =
      ENNReal.ofReal ({g : G k n | lnd g < 0}.indicator (fun g => S M F g * ‖φ g‖ ^ 2 * Real.exp (σ * lnd g)) g) := by
    intro g
    by_cases hg : lnd g < 0
    · have e : ∑' ξ : NonzeroVector k n, wt M F (ra ξ.1 ᵥ* g.val) = ENNReal.ofReal (S M F g) := by
        simp_rw [wt_eq]
        exact (ENNReal.ofReal_tsum_of_nonneg (fun ξ => Fr_nonneg M F hF.nn _) (summable_Fr_vecMul hb hbox hsa M hM F hF.cpt g)).symm
      rw [e, Set.indicator_of_mem (show g ∈ {g : G k n | lnd g < 0} from hg)]
      simp only [rho, hg, if_true]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (S_nonneg M F hF.nn g))]
      congr 1; ring
    · rw [Set.indicator_of_notMem (show g ∉ {g : G k n | lnd g < 0} from hg)]
      simp [rho, hg]
  simp_rw [h2]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_indicator_iff hEm).2 ?_)
    (ae_of_all _ fun g => Set.indicator_nonneg (fun g _ => hpos g) g), integral_indicator hEm]
  have := hI.re
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at this
  exact this

theorem re_calc (J Z : ℂ) (c e A σ : ℝ) :
    (J + (c : ℂ) * (e : ℂ) * ((A : ℂ) * Z) / ((σ : ℂ) - (1 + ((0 : ℝ) : ℂ) * I))).re = J.re + c * e * A * Z.re / (σ - 1) := by
  have e2 : ((σ : ℂ) - (1 + ((0 : ℝ) : ℂ) * I)) = ((σ - 1 : ℝ) : ℂ) := by push_cast; ring
  have e3 : (c : ℂ) * (e : ℂ) * ((A : ℂ) * Z) = ((c * e * A : ℝ) : ℂ) * Z := by push_cast; ring
  rw [e2, e3, add_re, div_ofReal_re, re_ofReal_mul]

end GeneralLinearForms.Proofs₂.JacquetShalikaSmallDeterminant
