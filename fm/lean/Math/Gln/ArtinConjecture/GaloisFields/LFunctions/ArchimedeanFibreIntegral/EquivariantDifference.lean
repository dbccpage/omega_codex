import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaSeries
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.KernelOperatorEquivariance
open ArtinGalois.Z

theorem top_sub {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (x : X.H)
    (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β₁ β₂ : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (c : ℂ) :
    X.top x α (β₁ - c • β₂) = X.top x α β₁ - c * X.top x α β₂ := by
  simp only [Setup.top, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => by ring

theorem eqv_sub {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (A η : X.ValuedDifferentialForm X.q) (c : ℂ)
    (hA : X.Eqv false A) (hη : X.Closed false η) :
    X.Eqv false (fun x a => A x a - c • η x a) where
  smooth a := (hA.smooth a).sub ((hη.smooth a).const_smul c)
  eqv g x hx a v := by
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      hA.eqv g x hx a v, hη.eqv g x hx a v, Matrix.mulVec_sub, Matrix.mulVec_smul]
  lev u hu x hx a := by simp only [hA.lev u hu x hx a, hη.lev u hu x hx a]
  scale r hr x hx a v := by
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      hA.scale r hr x hx a v, hη.scale r hr x hx a v]
  basic x hx a v i h := by
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      hA.basic x hx a v i h, hη.basic x hx a v i h, smul_zero, sub_zero]

end ArtinGaloisProofs.KernelOperatorEquivariance
