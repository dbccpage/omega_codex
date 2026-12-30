import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PolynomialVectors.ConvolutionIntegrands

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PolynomialVectorDensity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {n : ℕ}

theorem unitFun_one : uf ((1 : Matrix (Fin n) (Fin n) ℝ) : Mx n ℝ) = 1 := by
  have h : IsUnit (of ((1 : Matrix (Fin n) (Fin n) ℝ) : Mx n ℝ)) := by exact isUnit_one
  unfold uf; rw [dif_pos h]; apply Units.ext; simp only [IsUnit.unit_spec, Units.val_one]; rfl

theorem bump (L : GL (Fin n) ℝ → ℂ) (hL : Continuous L) (h1 : L 1 ≠ 0) :
    ∃ β : Mx n ℝ → ℂ, Cpt β ∧ ContDiff ℝ (⊤ : ℕ∞) β ∧ ∫ x, ex0 L x * β x ∂muM volume n n ≠ 0 := by
  obtain ⟨x0, hx0⟩ : ∃ x0 : Mx n ℝ, x0 = ((1 : Matrix (Fin n) (Fin n) ℝ) : Mx n ℝ) := ⟨_, rfl⟩
  have hu0 : IsUnit (of x0) := by rw [hx0]; exact isUnit_one
  obtain ⟨G, hGd⟩ : ∃ G : Mx n ℝ → ℂ, G = fun x => L (uf x) := ⟨_, rfl⟩
  have hG : ContinuousAt G x0 := by rw [hGd]; exact hL.continuousAt.comp (continuousAt_unitFun x0 hu0)
  have hG0 : G x0 = L 1 := by rw [hGd, hx0]; simp only; rw [unitFun_one]
  have hnormValuePos : 0 < ‖G x0‖ := by rw [hG0]; exact norm_pos_iff.mpr h1
  have hpos : 0 < ‖G x0‖ / 2 := by positivity
  have hev : ∀ᶠ x in 𝓝 x0, IsUnit (of x) ∧ ‖G x - G x0‖ < ‖G x0‖ / 2 := by
    refine (ev_unit x0 hu0).and ?_
    have := hG.eventually (Metric.ball_mem_nhds (G x0) hpos)
    exact this.mono fun x hx => by rwa [dist_eq_norm] at hx
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let b : ContDiffBump x0 := ⟨r / 4, r / 2, by positivity, by linarith⟩
  obtain ⟨β, hβd⟩ : ∃ β : Mx n ℝ → ℂ, β = fun x => ((b x : ℝ) : ℂ) := ⟨_, rfl⟩
  have hsupp : ∀ x, b x ≠ 0 → dist x x0 < r := by
    intro x hx
    have : x ∈ Function.support b := hx
    rw [b.support_eq, Metric.mem_ball] at this
    have : b.rOut = r / 2 := rfl
    linarith
  have hβ : Cpt β := by
    rw [hβd]
    refine ⟨Complex.continuous_ofReal.comp b.continuous, ?_, ?_⟩
    · exact b.hasCompactSupport.comp_left Complex.ofReal_zero
    · intro x hx
      have : x ∈ tsupport b := tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero b hx
      rw [b.tsupport_eq, Metric.mem_closedBall] at this
      have : b.rOut = r / 2 := rfl
      exact (hball (by linarith)).1
  refine ⟨β, hβ, ?_, ?_⟩
  · rw [hβd]; exact Complex.ofRealCLM.contDiff.comp b.contDiff
  · have hI : ∫ x, ex0 L x * β x ∂muM volume n n = ∫ x, G x * β x ∂muM volume n n := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show ex0 L x * β x = G x * β x
      rw [extendByZero_mul_eq_unitFun_mul L β hβ x, hGd]
    rw [hI]
    have hib : Integrable β (muM volume n n) := hβ.1.integrable_of_hasCompactSupport hβ.2.1
    have hbi : Integrable b (muM volume n n) := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
    have hiG : Integrable (fun x => G x * β x) (muM volume n n) := by
      refine (integ L hL β hβ).congr (Eventually.of_forall fun x => ?_)
      show ex0 L x * β x = G x * β x
      rw [extendByZero_mul_eq_unitFun_mul L β hβ x, hGd]
    have hsplit : ∫ x, G x * β x ∂muM volume n n =
        G x0 * ∫ x, β x ∂muM volume n n + ∫ x, (G x - G x0) * β x ∂muM volume n n := by
      have : ∫ x, (G x - G x0) * β x ∂muM volume n n =
          ∫ x, G x * β x ∂muM volume n n - G x0 * ∫ x, β x ∂muM volume n n := by
        rw [← integral_const_mul, ← integral_sub hiG (hib.const_mul _)]
        congr 1; funext x; ring
      rw [this]; ring
    have hb_pos : 0 < ∫ x, b x ∂muM volume n n := b.integral_pos
    have hβint : ∫ x, β x ∂muM volume n n = ((∫ x, b x ∂muM volume n n : ℝ) : ℂ) := by
      rw [hβd]; exact integral_ofReal
    have hbnd : ‖∫ x, (G x - G x0) * β x ∂muM volume n n‖ ≤ ∫ x, ‖G x0‖ / 2 * b x ∂muM volume n n := by
      refine norm_integral_le_of_norm_le (hbi.const_mul _) (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      have hbx : ‖β x‖ = b x := by rw [hβd]; simp [Complex.norm_real, abs_of_nonneg b.nonneg]
      rw [hbx]
      by_cases h0 : b x = 0
      · rw [h0]; simp
      · exact mul_le_mul_of_nonneg_right (hball (hsupp x h0)).2.le b.nonneg
    rw [integral_const_mul] at hbnd
    intro h
    rw [hsplit] at h
    have e1 : ‖G x0 * ∫ x, β x ∂muM volume n n‖ = ‖G x0‖ * ∫ x, b x ∂muM volume n n := by
      rw [norm_mul, hβint, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos]
    have h2 : G x0 * ∫ x, β x ∂muM volume n n = -∫ x, (G x - G x0) * β x ∂muM volume n n := by
      linear_combination h
    rw [h2, norm_neg] at e1
    have hprod : 0 < ‖G x0‖ * ∫ x, b x ∂muM volume n n := mul_pos hnormValuePos hb_pos
    have e3 : ‖G x0‖ / 2 * ∫ x, b x ∂muM volume n n = (‖G x0‖ * ∫ x, b x ∂muM volume n n) / 2 := by ring
    linarith

end
end GeneralLinearForms.GodementJacquet.PolynomialVectorDensity
