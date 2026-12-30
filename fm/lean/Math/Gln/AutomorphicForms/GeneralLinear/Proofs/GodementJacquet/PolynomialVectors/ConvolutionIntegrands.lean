import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PolynomialVectors.SignType

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PolynomialVectorDensity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {n : ℕ}

def uf (x : Mx n ℝ) : GL (Fin n) ℝ := if h : IsUnit (of x) then h.unit else 1

theorem det_cont : Continuous fun x : Mx n ℝ => (of x).det := by
  have : Continuous fun x : Mx n ℝ => (of x : Matrix (Fin n) (Fin n) ℝ) := continuous_id
  exact this.matrix_det

theorem unit_iff (x : Mx n ℝ) : IsUnit (of x) ↔ (of x).det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem ev_unit (x0 : Mx n ℝ) (h0 : IsUnit (of x0)) : ∀ᶠ x in 𝓝 x0, IsUnit (of x) := by
  have := (det_cont.continuousAt (x := x0)).eventually_ne ((unit_iff x0).mp h0)
  exact this.mono fun x hx => (unit_iff x).mpr hx

theorem continuousAt_unitFun (x0 : Mx n ℝ) (h0 : IsUnit (of x0)) : ContinuousAt uf x0 := by
  rw [Units.isInducing_embedProduct.continuousAt_iff]
  have hid : Continuous fun x : Mx n ℝ => (of x : Matrix (Fin n) (Fin n) ℝ) := continuous_id
  have hinv : ContinuousAt (fun x : Mx n ℝ => (of x)⁻¹) x0 := by
    have := continuousAt_matrix_inv (of x0)
      (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ ((unit_iff x0).mp h0))
    exact this.comp hid.continuousAt
  have hc : ContinuousAt (fun x : Mx n ℝ => ((of x : Matrix (Fin n) (Fin n) ℝ), MulOpposite.op (of x)⁻¹)) x0 :=
    hid.continuousAt.prodMk (MulOpposite.continuous_op.continuousAt.comp hinv)
  refine hc.congr ?_
  filter_upwards [ev_unit x0 h0] with x hx
  rw [Function.comp_apply, uf, dif_pos hx]
  refine Prod.ext ?_ ?_
  · simp
  · simp [Matrix.coe_units_inv]

theorem extendByZero_mul_eq_unitFun_mul (F : GL (Fin n) ℝ → ℂ) (β : Mx n ℝ → ℂ) (hβ : Cpt β) (x : Mx n ℝ) :
    ex0 F x * β x = F (uf x) * β x := by
  by_cases hx : IsUnit (of x)
  · simp [ex0, uf, hx]
  · have : β x = 0 := by
      by_contra h; exact hx (hβ.2.2 (subset_tsupport _ h))
    simp [this]

theorem cont_mul (F : GL (Fin n) ℝ → ℂ) (hF : Continuous F) (β : Mx n ℝ → ℂ) (hβ : Cpt β) :
    Continuous (fun x => ex0 F x * β x) := by
  have e : (fun x => ex0 F x * β x) = fun x => F (uf x) * β x := funext (extendByZero_mul_eq_unitFun_mul F β hβ)
  rw [e, continuous_iff_continuousAt]
  intro x0
  by_cases h0 : IsUnit (of x0)
  · exact ((hF.continuousAt).comp (continuousAt_unitFun x0 h0)).mul hβ.1.continuousAt
  · have hx0 : x0 ∉ tsupport β := fun h => h0 (hβ.2.2 h)
    have hz : β =ᶠ[𝓝 x0] 0 := notMem_tsupport_iff_eventuallyEq.mp hx0
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [hz] with x hx
    simp [hx]

instance fin_cpt : IsFiniteMeasureOnCompacts (muM (volume : Measure ℝ) n n) := by
  unfold muM; infer_instance

instance open_pos : (muM (volume : Measure ℝ) n n).IsOpenPosMeasure := by
  unfold muM; infer_instance

theorem integ (F : GL (Fin n) ℝ → ℂ) (hF : Continuous F) (β : Mx n ℝ → ℂ) (hβ : Cpt β) :
    Integrable (fun x => ex0 F x * β x) (muM volume n n) := by
  refine (cont_mul F hF β hβ).integrable_of_hasCompactSupport ?_
  exact hβ.2.1.mul_left

theorem convolution_sub (β : Mx n ℝ → ℂ) (hβ : Cpt β) (f p f' p' : GL (Fin n) ℝ → ℂ) (hf : Continuous f)
    (hp : Continuous p) (h1 : Cnv volume (MonoidHom.id _) β f f') (h2 : Cnv volume (MonoidHom.id _) β p p') :
    Cnv volume (MonoidHom.id _) β (p - f) (p' - f') := by
  intro g
  have i1 := integ (fun y => f (g * y)) (hf.comp (continuous_const.mul continuous_id)) β hβ
  have i2 := integ (fun y => p (g * y)) (hp.comp (continuous_const.mul continuous_id)) β hβ
  simp only [Pi.sub_apply]
  rw [h1 g, h2 g]
  simp only [MonoidHom.id_apply]
  rw [← integral_sub i2 i1]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ex0]
  split_ifs <;> simp [sub_mul]

end
end GeneralLinearForms.GodementJacquet.PolynomialVectorDensity
