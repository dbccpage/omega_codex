import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.IntegralClosure.PrimitivePolynomial
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.IntegralClosure.LocalRingPlace

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.IntegralClosureInertia
open Polynomial
noncomputable section

attribute [local instance 10] polAlg

variable (L : Type) [Field L] [Algebra (RatFunc ℂ) L] [Algebra ℂ L] [IsScalarTower ℂ (RatFunc ℂ) L]
  [FiniteDimensional (RatFunc ℂ) L] [IsGalois (RatFunc ℂ) L]

def yR : PolynomialIntegralClosure₂ L := ⟨yL L, primitiveElement_isIntegral L⟩

theorem prod_R : (PrimitiveElementMinpoly L).map (aeval (xg L) : ℂ[X] →ₐ[ℂ] PolynomialIntegralClosure₂ L).toRingHom =
    ∏ g : L ≃ₐ[RatFunc ℂ] L, (X - C (rho L g (yR L))) := by
  apply map_injective (PolynomialIntegralClosure₂ L).val.toRingHom (fun a b h => Subtype.ext h)
  rw [map_map, val_comp_aeval, Polynomial.map_prod]
  have h : (PrimitiveElementMinpoly L).map (algebraMap ℂ[X] L) = (minpoly (RatFunc ℂ) (yL L)).map (algebraMap (RatFunc ℂ) L) := by
    rw [← primitivePolynomial_map_eq_minpoly, map_map]; rfl
  rw [h, prod_eq]
  simp only [Polynomial.map_sub, map_X, map_C]
  rfl

theorem prim_all : ∃ Δ : ℂ[X], Prim (rho L) (xg L) (yR L) (PrimitiveElementMinpoly L) Δ := by
  obtain ⟨D1, hD1, hD⟩ := exists_D1 L
  obtain ⟨A, B, D2, hD2, hAB⟩ := exists_bezout_minpoly_derivative L
  refine ⟨D1 * D2, ?_⟩
  exact {
    dom := inferInstance
    fix := rho_x
    int := fun f => by
      obtain ⟨q, hm, hq⟩ := mem_polynomialIntegralClosure_iff.1 f.2
      exact ⟨q, hm, Subtype.ext (by rw [coe_ev, aeval_def, hq]; rfl)⟩
    mon := primitivePolynomial_monic L
    prod := prod_R L
    ker := fun q hq => primitivePolynomial_dvd_of_aeval_eq_zero L (by
      have h := coe_ev L (yR L) q
      rw [hq] at h
      exact h.symm)
    ne := mul_ne_zero hD1 hD2
    den := fun f => by
      obtain ⟨q, hq⟩ := den_mem L D1 hD f.2
      refine ⟨C D2 * q, Subtype.ext ?_⟩
      rw [Subalgebra.coe_mul, coe_aeval, coe_ev, map_mul, aeval_mul, aeval_C]
      change _ = _ * aeval (yL L) q
      rw [← hq]; ring
    sep := fun u hu => sep_at (PrimitiveElementMinpoly L) A B D2 hAB u fun h => hu (by rw [eval_mul, h, mul_zero]) }

theorem ap_ap : IntegralClosurePrimitiveElement := by
  intro L _ _ _ _ _ _
  obtain ⟨Δ, hP⟩ := prim_all L
  exact ⟨PolynomialIntegralClosure₂ L, rho L, xg L, yR L, PrimitiveElementMinpoly L, Δ, rfl, coe_rho, hP, place_of⟩

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.IntegralClosureInertia
