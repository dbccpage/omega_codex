import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.WhittakerFunctional.Support
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.OscillatoryIntegrals.LineDerivative

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates (rowReplacedIdentity₂ inverseRowEntry e0 NonzeroCoordinateSet isOpen_nonzeroCoordinateSet)

section
variable {n l : ℕ} (L : Fin n) (hL : L.val + 1 = l) (p0 : Fin l) (hp : p0.val + 1 = l)

theorem continuousOn_rowM_inverseRowEntry : ContinuousOn (fun ξ : Fin l → ℝ => (rowReplacedIdentity₂ l (inverseRowEntry p0 ξ) : Matrix (Fin n) (Fin n) ℝ)) (NonzeroCoordinateSet p0) := by
  refine continuousOn_pi.2 fun c => continuousOn_pi.2 fun d => ?_
  by_cases hc : c.val + 1 = l
  · simp only [rowReplacedIdentity₂, of_apply, hc, if_true]; exact (GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.contDiffOn_inverseRowEntry p0 d).continuousOn
  · simp only [rowReplacedIdentity₂, of_apply, hc, if_false]; exact continuousOn_const

theorem ext_cont : Continuous (fun ξ : Fin l → ℝ => (rowReplacedIdentity₂ l (GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.ext ξ) : Matrix (Fin n) (Fin n) ℝ)) := by
  refine continuous_pi fun c => continuous_pi fun d => ?_
  by_cases hc : c.val + 1 = l
  · simp only [rowReplacedIdentity₂, of_apply, hc, if_true]; exact (GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.ext_smooth d).continuous
  · simp only [rowReplacedIdentity₂, of_apply, hc, if_false]; exact continuous_const

include hL hp

theorem gi_cont : ContinuousOn (fun ξ => (gam n l ξ)⁻¹) (NonzeroCoordinateSet p0) := by
  rw [Units.isInducing_embedProduct.continuousOn_iff]
  refine ((continuousOn_rowM_inverseRowEntry p0).prodMk (MulOpposite.continuous_op.comp_continuousOn (ext_cont (n := n)).continuousOn)).congr ?_
  intro ξ hξ
  refine Prod.ext ?_ ?_
  · show ((gam n l ξ)⁻¹ : GL (Fin n) ℝ).val = _
    rw [GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.gam_inv L hL p0 hp ξ hξ]
  · show MulOpposite.op (((gam n l ξ)⁻¹)⁻¹ : GL (Fin n) ℝ).val = _
    rw [inv_inv, GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.gam_val L hL p0 hp ξ hξ]; rfl

theorem H_cont (F : (Fin l → ℝ) → ℂ) (hF : Bump l F) (Φ : GL (Fin n) ℝ → ℂ) (hΦ : Continuous Φ) (γ : GL (Fin n) ℝ) :
    Continuous (fun p : (Fin l → ℝ) × (Fin l → ℝ) =>
      F p.2 * exp (-(2 * Real.pi * I * (p.2 ⬝ᵥ p.1 : ℝ))) * Φ (col l p.1 * (gam n l p.2)⁻¹ * γ)) := by
  have hU : IsOpen (Prod.snd ⁻¹' NonzeroCoordinateSet p0 : Set ((Fin l → ℝ) × (Fin l → ℝ))) := (isOpen_nonzeroCoordinateSet p0).preimage continuous_snd
  refine ContinuousOn.continuous_of_tsupport_subset ?_ hU ?_
  · have hg : ContinuousOn (fun p : (Fin l → ℝ) × (Fin l → ℝ) => (col l p.1 : GL (Fin n) ℝ) * (gam n l p.2)⁻¹ * γ)
        (Prod.snd ⁻¹' NonzeroCoordinateSet p0) := by
      refine ContinuousOn.mul (ContinuousOn.mul ((GeneralLinearForms.Proofs₂.MatrixMapContinuity.cont_col l).comp continuous_fst).continuousOn ?_)
        continuousOn_const
      exact (gi_cont L hL p0 hp).comp continuous_snd.continuousOn (fun p hp => hp)
    have he : Continuous (fun p : (Fin l → ℝ) × (Fin l → ℝ) => exp (-(2 * Real.pi * I * (p.2 ⬝ᵥ p.1 : ℝ)))) :=
      Continuous.cexp (Continuous.neg (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_snd.dotProduct continuous_fst))))
    exact ((hF.1.continuous.comp continuous_snd).continuousOn.mul he.continuousOn).mul (hΦ.comp_continuousOn hg)
  · have h1 : tsupport (fun p : (Fin l → ℝ) × (Fin l → ℝ) => F p.2) ⊆ Prod.snd ⁻¹' tsupport F :=
      closure_minimal (fun p hp => subset_tsupport F hp) ((isClosed_tsupport F).preimage continuous_snd)
    exact ((tsupport_mul_subset_left.trans tsupport_mul_subset_left).trans h1).trans
      (Set.preimage_mono (GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.bump_U p0 hp hF))

end
end GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
