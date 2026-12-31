import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.PolynomialLift

noncomputable section

namespace PadicSections.G.FixedElementsCharP

open PadicSections.G.NorthcottReduction PadicSections.G.BoundedPolynomialFiniteness PadicSections.G.StandardBoundingSetNorthcott PadicSections.G.IntegralOfValuationBound PadicSections.G.ValuationBoundedElements PadicSections.G.ValuationBoundedPolynomials PadicSections.G.MinpolyDegreeBoundStatements
open PadicSections.G.IntegralPowerLifting Polynomial

theorem charP_of_algebra_rationalFunctionField (p d : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k] :
    CharP k p := by
  haveI : CharP (MvRatFuncZMod p d) p :=
    charP_of_injective_algebraMap (IsFractionRing.injective (Ap p d) (MvRatFuncZMod p d)) p
  exact charP_of_injective_algebraMap (algebraMap (MvRatFuncZMod p d) k).injective p

theorem algEquiv_coeff_prod_embeddings (p d : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k]
    (L : IntermediateField (MvRatFuncZMod p d) k) [FiniteDimensional (MvRatFuncZMod p d) L] (y₀ y₁ : L)
    (σ : k ≃ₐ[MvRatFuncZMod p d] k) (j : ℕ) :
    σ ((∏ τ : L →ₐ[MvRatFuncZMod p d] k, (C (τ y₀) * X - C (τ y₁))).coeff j) =
      (∏ τ : L →ₐ[MvRatFuncZMod p d] k, (C (τ y₀) * X - C (τ y₁))).coeff j := by
  have h1 : σ ((∏ τ : L →ₐ[MvRatFuncZMod p d] k, (C (τ y₀) * X - C (τ y₁))).coeff j) =
      ((∏ τ : L →ₐ[MvRatFuncZMod p d] k, (C (τ y₀) * X - C (τ y₁))).map (σ : k →+* k)).coeff j := by
    rw [Polynomial.coeff_map]; rfl
  rw [h1]
  refine congrArg (fun q : k[X] => q.coeff j) ?_
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  let e : (L →ₐ[MvRatFuncZMod p d] k) ≃ (L →ₐ[MvRatFuncZMod p d] k) :=
    { toFun := fun τ => (σ : k →ₐ[MvRatFuncZMod p d] k).comp τ
      invFun := fun τ => (σ.symm : k →ₐ[MvRatFuncZMod p d] k).comp τ
      left_inv := fun τ => by ext x; simp
      right_inv := fun τ => by ext x; simp }
  exact Fintype.prod_equiv e _ _ (fun τ => rfl)

end PadicSections.G.FixedElementsCharP
