import Gln.ArtinConjecture.GaloisFields.LFunctions.GindikinHomotopy.DegreeZero
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.DerivativeGrowth
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ActionAndMeasure
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.KernelIntegralGindikinTerm
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy

section defs
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : ArtinGalois.Z.Setup K N)

theorem kernel_integral_eq_integral_kernelIntegrand (s : ℂ) {n : ℕ} (om : X.H → X.H → FiniteAdelicGeneralLinear₂ K N → (Fin n → X.H × X.H) → X.δ → ℂ) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N)
    (v : Fin n → X.H) : coneKernelIntegral X s om x a v = ∫ x' in X.cone, kernelIntegrand X s om x a v x' := rfl

end defs

end ArtinGaloisProofs.KernelIntegralGindikinTerm
