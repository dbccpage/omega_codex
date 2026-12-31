import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.CasimirOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Smoothing.CapelliConvolution

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LaplaceCasimirConvolution
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.LaplaceEigenvalues
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives (V)
open GeneralLinearForms.GodementJacquet.PolynomialVectorDensity (uf extendByZero_mul_eq_unitFun_mul)
open GeneralLinearForms.GodementJacquet.ConvolutionSmoothness

variable {n : ℕ}

theorem om_convolution (h1 : ConverseTheoremPreliminaries.St_r1) {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) {β : V n → ℂ} (hβ : Cpt β) (hdui : DifferentiationUnderIntegralGL) (hc : CasimirCommutesRightTranslation) (l : ℂ)
    (he : ∀ x, om f x = l * f x) (h : GL (Fin n) ℝ) :
    om (fun h => ∫ x, ex0 (fun y => f (h * y)) x * β x ∂muM volume n n) h = l * ∫ x, ex0 (fun y => f (h * y)) x * β x ∂muM volume n n := by
  have key := wordDeriv_convolution_eq_integral h1 hf hβ hdui
  have e1 : om (fun h => ∫ x, ex0 (fun y => f (h * y)) x * β x ∂muM volume n n) h =
      ∫ x, om (fun h => ex0 (fun y => f (h * y)) x * β x) h ∂muM volume n n := by
    unfold LaplaceEigenvalues.om
    simp only [key.2]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => F_int h1 hf hβ _ h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => F_int h1 hf hβ _ h]
  rw [e1, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show om (fun h => ex0 (fun y => f (h * y)) x * β x) h = l * (ex0 (fun y => f (h * y)) x * β x)
  have e2 : om (β x • fun h => f (h * uf x)) h = β x * om (fun h => f (h * uf x)) h := by
    unfold LaplaceEigenvalues.om
    simp only [GeneralLinearForms.GodementJacquet.ConvolutionRealPlace.wd_smul h1 ((h1 n f hf).2.1 _), Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [F_eq h1 hf hβ, e2, hc n f h (uf x) hf, he, extendByZero_mul_eq_unitFun_mul (fun y => f (h * y)) β hβ x]
  ring

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.St_r1 → GodementJacquet.St_lcR → GodementJacquet.St_lin → GodementJacquet.DifferentiationUnderIntegralGL → GodementJacquet.RealPlaceAdelicEmbedding → GodementJacquet.RealConvolutionSmoothing → CasimirCommutesRightTranslation → LaplaceEigenvalueReductionAlongMap → RealConvolutionPreserves := by
  intro _ h1 _ _ hdui _ _ homc hlap k _ _ _ n τ e Φ Φ' β _ hβ _ hcv c hL
  rw [hlap] at hL ⊢
  intro g
  have hs : IsSmoothOnRealGroup fun y => Φ (g * infinitePlaceEmbedding (InfinitePlace.mk τ) e y) := (hL g).1
  have he : ∀ x, om (fun y => Φ (g * infinitePlaceEmbedding (InfinitePlace.mk τ) e y)) x = (-2 * c) * (fun y => Φ (g * infinitePlaceEmbedding (InfinitePlace.mk τ) e y)) x := by
    intro x
    have h2 : -(1 / 2) * om (fun y => Φ (g * infinitePlaceEmbedding (InfinitePlace.mk τ) e y)) x = c * Φ (g * infinitePlaceEmbedding (InfinitePlace.mk τ) e x) := (hL g).2 x
    show _ = -2 * c * Φ (g * infinitePlaceEmbedding (InfinitePlace.mk τ) e x)
    linear_combination (-2) * h2
  have hcv' : (fun h => Φ' (g * infinitePlaceEmbedding (InfinitePlace.mk τ) e h)) =
      fun h => ∫ x, ex0 (fun y => (fun y => Φ (g * infinitePlaceEmbedding (InfinitePlace.mk τ) e y)) (h * y)) x * β x ∂muM volume n n := by
    funext h
    rw [hcv (g * infinitePlaceEmbedding (InfinitePlace.mk τ) e h)]
    simp only [map_mul, mul_assoc]
  rw [hcv']
  refine ⟨(wordDeriv_convolution_eq_integral h1 hs hβ hdui).1, fun h => ?_⟩
  show -(1 / 2) * om _ h = _
  rw [om_convolution h1 hs hβ hdui homc _ he h]
  ring

end GeneralLinearForms.Proofs₂.LaplaceCasimirConvolution
