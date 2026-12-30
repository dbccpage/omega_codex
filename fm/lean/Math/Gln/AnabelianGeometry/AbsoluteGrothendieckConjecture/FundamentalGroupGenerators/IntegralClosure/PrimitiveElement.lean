import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.IntegralClosure.Basic

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.IntegralClosureInertia
open Polynomial
noncomputable section

attribute [local instance 10] polAlg

variable {L : Type} [Field L] [Algebra (RatFunc ℂ) L] [Algebra ℂ L] [IsScalarTower ℂ (RatFunc ℂ) L]
  [FiniteDimensional (RatFunc ℂ) L] [IsGalois (RatFunc ℂ) L]

theorem polAlg_inj : Function.Injective (algebraMap ℂ[X] L) := fun _ _ h =>
  RatFunc.algebraMap_injective ℂ ((algebraMap (RatFunc ℂ) L).injective h)

theorem exists_mult (z : L) : ∃ c : ℂ[X], c ≠ 0 ∧ IsIntegral ℂ[X] (algebraMap ℂ[X] L c * z) := by
  have h : IsAlgebraic ℂ[X] z :=
    (IsFractionRing.isAlgebraic_iff ℂ[X] (RatFunc ℂ) L).2 (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨c, hc, hi⟩ := h.exists_integral_multiple
  exact ⟨c, hc, by rwa [Algebra.smul_def] at hi⟩

theorem exists_prim : ∃ y : L, IsIntegral ℂ[X] y ∧ Algebra.adjoin (RatFunc ℂ) {y} = ⊤ := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (RatFunc ℂ) L
  obtain ⟨c, hc, hi⟩ := exists_mult α
  refine ⟨_, hi, ?_⟩
  have hcy : algebraMap ℂ[X] L c ≠ 0 := fun h => hc (polAlg_inj (h.trans (map_zero _).symm))
  have h1 : IntermediateField.adjoin (RatFunc ℂ) {algebraMap ℂ[X] L c * α} = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have : α = (algebraMap (RatFunc ℂ) L (algebraMap ℂ[X] (RatFunc ℂ) c))⁻¹ * (algebraMap ℂ[X] L c * α) := by
      rw [← polAlg_apply, ← mul_assoc, inv_mul_cancel₀ hcy, one_mul]
    have hmem : (algebraMap (RatFunc ℂ) L (algebraMap ℂ[X] (RatFunc ℂ) c))⁻¹ * (algebraMap ℂ[X] L c * α) ∈
        IntermediateField.adjoin (RatFunc ℂ) {algebraMap ℂ[X] L c * α} :=
      mul_mem (inv_mem (IntermediateField.algebraMap_mem _ _)) (IntermediateField.mem_adjoin_simple_self _ _)
    rwa [← this] at hmem
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic _), h1, IntermediateField.top_toSubalgebra]

variable (L)

def yL : L := (exists_prim (L := L)).choose

theorem primitiveElement_isIntegral : IsIntegral ℂ[X] (yL L) := (exists_prim (L := L)).choose_spec.1

theorem adjoin_primitiveElement_eq_top : Algebra.adjoin (RatFunc ℂ) {yL L} = ⊤ := (exists_prim (L := L)).choose_spec.2

def pb : PowerBasis (RatFunc ℂ) L :=
  PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (yL L)) (adjoin_primitiveElement_eq_top L)

theorem primitive_element_powerBasis_gen : (pb L).gen = yL L := rfl

theorem discr_int : IsIntegral ℂ[X] (Algebra.discr (RatFunc ℂ) (pb L).basis) :=
  Algebra.discr_isIntegral (RatFunc ℂ) fun i => by
    rw [PowerBasis.coe_basis, primitive_element_powerBasis_gen]; exact (primitiveElement_isIntegral L).pow _

theorem exists_D1 : ∃ D1 : ℂ[X], D1 ≠ 0 ∧
    algebraMap ℂ[X] (RatFunc ℂ) D1 = Algebra.discr (RatFunc ℂ) (pb L).basis := by
  obtain ⟨D1, h⟩ := IsIntegrallyClosed.isIntegral_iff.1 (discr_int L)
  refine ⟨D1, fun h0 => Algebra.discr_not_zero_of_basis (RatFunc ℂ) (pb L).basis ?_, h⟩
  rw [← h, h0, map_zero]

theorem den_mem (D1 : ℂ[X]) (hD : algebraMap ℂ[X] (RatFunc ℂ) D1 = Algebra.discr (RatFunc ℂ) (pb L).basis)
    {z : L} (hz : IsIntegral ℂ[X] z) : ∃ q : ℂ[X][X], algebraMap ℂ[X] L D1 * z = aeval (yL L) q := by
  have := Algebra.discr_mul_isIntegral_mem_adjoin (RatFunc ℂ) (B := pb L) (primitiveElement_isIntegral L) hz
  rw [Algebra.smul_def, ← hD, ← IsScalarTower.algebraMap_apply, primitive_element_powerBasis_gen,
    Algebra.adjoin_singleton_eq_range_aeval] at this
  obtain ⟨q, hq⟩ := this
  exact ⟨q, hq.symm⟩

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.IntegralClosureInertia
