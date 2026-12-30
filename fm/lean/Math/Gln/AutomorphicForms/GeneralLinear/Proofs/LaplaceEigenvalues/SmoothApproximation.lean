import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.CasimirOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BumpFunctions.InvariantConvolution

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LaplaceApproximation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.LaplaceEigenvalues GeneralLinearForms.GodementJacquet.BumpConvolutionApproximation

theorem main : GodementJacquet.St_lcR → GodementJacquet.St_lin → GodementJacquet.RealPlaceAdelicEmbedding → GodementJacquet.RealConvolutionSmoothing → GodementJacquet.ExistsBumpNearIdentityMatrix → GodementJacquet.RealConvolutionSobolevSmoothing → RealConvolutionPreserves → LaplaceEigenfunctionApproximation := by
  intro hlc hlin _ _ hbmp hsm4 hsm1 k _ _ _ _ n τ e φ l hφ hrot hinf
  have hL := hlc.2
  choose β hc hs h0 h1 hsup hinv using fun i : ℕ => hbmp n (1 / ((i : ℝ) + 1)) (by positivity)
  obtain ⟨B, hB⟩ := hφ.2.1
  have hcont : ∀ g, Continuous fun y : GL (Fin n) ℝ => φ (g * infinitePlaceEmbedding _ e y) := by
    intro g
    obtain ⟨Φ, hΦ, he⟩ := hinf.1 g
    have : (fun y : GL (Fin n) ℝ => φ (g * infinitePlaceEmbedding _ e y)) = fun y => Φ y.val := funext he
    rw [this]
    have hv : Continuous fun y : GL (Fin n) ℝ => (y.val : Matrix (Fin n) (Fin n) ℝ) := Units.continuous_val
    refine hΦ.continuousOn.comp_continuous hv fun y => ?_
    exact ((Matrix.isUnit_iff_isUnit_det _).1 y.isUnit).ne_zero
  let u : ℕ → G k n → ℂ := fun i g => ∫ x, ex0 (fun y => φ (g * infinitePlaceEmbedding _ e y)) x * (β i x : ℂ) ∂muM volume n n
  have hcnv : ∀ i, Cnv volume (infinitePlaceEmbedding _ e) (fun x => (β i x : ℂ)) φ (u i) := fun i g => rfl
  have hsm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => (β i x : ℂ)) := fun i => Complex.ofRealCLM.contDiff.comp (hs i)
  refine ⟨u, B, fun i => ⟨hsm4 k n τ e φ (u i) _ hφ (hc i) (hsm i) (hcnv i), rot hlin hL _ φ (u i) (β i) (hinv i) hrot (hcnv i),
    hsm1 k n τ e φ (u i) _ hφ.1 (hc i) (hsm i) (hcnv i) l hinf, fun g => ?_⟩, fun g => ?_⟩
  · exact bound _ B (fun y => hB _) (β i) (hc i) (h0 i) (h1 i)
  · have := lim _ (hcont g) β hc h0 h1 hsup
    simpa using this

end GeneralLinearForms.Proofs₂.LaplaceApproximation
