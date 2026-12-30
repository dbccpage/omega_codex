import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.WhittakerFunctional.Positivity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates (rowReplacedIdentity₂ inverseRowEntry e0 NonzeroCoordinateSet isOpen_nonzeroCoordinateSet)

theorem main : ReductionTheory.St_mat → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → ConverseTheoremPreliminaries.St_r1 → St_ext → OscillatoryIntegralModerateGrowth → OscillatoryIntegralEquivariance → WhittakerFunctionalPartialInductionStep → WhittakerInductionStep := by
  intro hm hwl hr1 hext _ _ hwsr n l c T hbd hl0 hln hI
  obtain ⟨L, hL⟩ : ∃ L : Fin n, L.val + 1 = l := ⟨⟨l - 1, by omega⟩, by simp; omega⟩
  obtain ⟨p0, hp⟩ : ∃ p0 : Fin l, p0.val + 1 = l := ⟨⟨l - 1, by omega⟩, by simp; omega⟩
  have hln' : l ≤ n := hln.le
  obtain ⟨ω, hωc, hω1, hω⟩ := hI.low
  have hωc' : ContinuousOn ω {γ | Low l γ} := by simpa using hωc
  have hspan := (hext n c).2.1
  obtain ⟨r, M, hbd'⟩ := hI.bd
  have hTc : ∀ f ∈ SmoothRealPrincipalSeries n c, Continuous (T f) := fun f hf => (hr1 n _ ((hbd' 0).choose_spec f hf).1.1).1
  have hg : ContinuousOn (fun ξ => (gam n l ξ)⁻¹ * (1 : GL (Fin n) ℝ)) (NonzeroCoordinateSet p0) :=
    (gi_cont L hL p0 hp).mul continuousOn_const
  have hd : Continuous fun g : GL (Fin n) ℝ => ((|g.val.det| : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_abs.comp (Units.continuous_val.matrix_det))
  have hwc : ContinuousOn (fun ξ => wt ω (1 : GL (Fin n) ℝ) ξ) (NonzeroCoordinateSet p0) :=
    (hωc'.comp hg (fun ξ hξ => Low_gam_inv_mul L hL p0 hp hm ξ hξ 1 (low_one _))).mul (hd.comp_continuousOn hg)
  have hw1 : wt ω (1 : GL (Fin n) ℝ) (e0 l) = 1 := by
    have e1 : (gam n l (e0 l))⁻¹ * (1 : GL (Fin n) ℝ) = 1 := by rw [gam_e0 L hL p0 hp, inv_one, one_mul]
    unfold wt
    rw [e1, hω1, Units.val_one, det_one, abs_one, Complex.ofReal_one, one_mul]
  obtain ⟨F, hF, hF1⟩ := exists_bump_integral_mul_eq_one L hL p0 hp _ hwc hw1
  have kf' : ∀ f ∈ SmoothRealPrincipalSeries n c, HasBoundedCellSupport l f → ∀ γ, Low (l - 1) γ →
      osc l F (T f) γ = (∫ ξ, F ξ * wt ω γ ξ) * ∫ y, exp (-(2 * Real.pi * I * (lastEntry y : ℝ))) * T f (col l y) := by
    intro f hf hc γ hγ
    have e : (fun ξ => F ξ * ω ((gam n l ξ)⁻¹ * γ) * ((|((gam n l ξ)⁻¹ * γ).val.det| : ℝ) : ℂ)) =
        fun ξ => F ξ * wt ω γ ξ := by
      funext ξ; unfold wt; ring
    rw [kf L hL p0 hp hln' hln hm hr1 c T hI ω hω f hf hc (hTc f hf) F hF γ hγ, e]
  obtain ⟨hlin, hrt, hbdw, heq⟩ := hwsr n l c T F hbd hl0 hln hF hI
  refine ⟨F, ⟨hlin, hrt, hbdw, heq, ⟨fun γ => ∫ ξ, F ξ * wt ω γ ξ, continuousOn_integral_mul_wt L hL p0 hp hm ω hωc' F hF, hF1, ?_⟩, ?_, ?_⟩⟩
  · intro f hf hc γ hγ
    rw [kf' f hf hc γ hγ, kf' f hf hc 1 (low_one _), hF1, one_mul]
  · intro f hf hz
    exact zero_f L hL p0 hp hln' hm hwl hr1 c T hI f hf hz F hF
  · intro f hf hc hpos
    rw [kf' f hf hc 1 (low_one _), hF1, one_mul]
    exact pos_f hl0 hln hm hr1 c hspan T hI f hf hc (hTc f hf) hpos

end GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
