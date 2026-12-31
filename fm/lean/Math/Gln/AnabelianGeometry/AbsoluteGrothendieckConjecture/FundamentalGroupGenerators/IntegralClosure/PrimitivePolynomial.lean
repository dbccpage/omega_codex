import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.IntegralClosure.PrimitiveElement

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.IntegralClosureInertia
open Polynomial
noncomputable section

attribute [local instance 10] polAlg

theorem smul_poly (s : ℂ[X]) (a : (RatFunc ℂ)[X]) : s • a = C (algebraMap ℂ[X] (RatFunc ℂ) s) * a := by
  ext i; rw [coeff_smul, coeff_C_mul]; exact Algebra.smul_def s (a.coeff i)

theorem sep_at (F A B : ℂ[X][X]) (D2 : ℂ[X]) (h : A * F + B * derivative F = C D2) (u : ℂ)
    (hu : D2.eval u ≠ 0) : (F.map (evalRingHom u)).Separable := by
  have h2 := congrArg (Polynomial.map (evalRingHom u)) h
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map] at h2
  refine ⟨C (D2.eval u)⁻¹ * A.map (evalRingHom u), C (D2.eval u)⁻¹ * B.map (evalRingHom u), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, h2, ← C_mul, coe_evalRingHom, inv_mul_cancel₀ hu, C_1]

variable (L : Type) [Field L] [Algebra (RatFunc ℂ) L] [Algebra ℂ L] [IsScalarTower ℂ (RatFunc ℂ) L]
  [FiniteDimensional (RatFunc ℂ) L] [IsGalois (RatFunc ℂ) L]

def PrimitiveElementMinpoly : ℂ[X][X] := minpoly ℂ[X] (yL L)

theorem primitivePolynomial_monic : (PrimitiveElementMinpoly L).Monic := minpoly.monic (primitiveElement_isIntegral L)

theorem primitivePolynomial_map_eq_minpoly : (PrimitiveElementMinpoly L).map (algebraMap ℂ[X] (RatFunc ℂ)) = minpoly (RatFunc ℂ) (yL L) :=
  (minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc ℂ) (primitiveElement_isIntegral L)).symm

theorem isTorsionFree_over_polynomial : Module.IsTorsionFree ℂ[X] L := ⟨fun r hr a b h => by
  have h0 : algebraMap ℂ[X] L r ≠ 0 := fun h0 => hr.ne_zero (polAlg_inj (h0.trans (map_zero _).symm))
  dsimp only at h
  rw [Algebra.smul_def, Algebra.smul_def] at h
  exact mul_left_cancel₀ h0 h⟩

theorem primitivePolynomial_dvd_of_aeval_eq_zero {q : ℂ[X][X]} (hq : aeval (yL L) q = 0) : PrimitiveElementMinpoly L ∣ q :=
  haveI := isTorsionFree_over_polynomial L
  minpoly.isIntegrallyClosed_dvd (primitiveElement_isIntegral L) hq

theorem gal_inj : Function.Injective fun g : L ≃ₐ[RatFunc ℂ] L => g (yL L) := by
  intro g h hgh
  have : (g : L →ₐ[RatFunc ℂ] L) = h := AlgHom.ext_of_adjoin_eq_top (adjoin_primitiveElement_eq_top L) fun z hz => by
    rw [Set.mem_singleton_iff.1 hz]; exact hgh
  exact AlgEquiv.ext fun z => AlgHom.congr_fun this z

theorem prod_eq : (minpoly (RatFunc ℂ) (yL L)).map (algebraMap (RatFunc ℂ) L) =
    ∏ g : L ≃ₐ[RatFunc ℂ] L, (X - C (g (yL L))) := by
  have hm : (∏ g : L ≃ₐ[RatFunc ℂ] L, (X - C (g (yL L)))).Monic :=
    monic_prod_of_monic _ _ fun g _ => monic_X_sub_C _
  have hdvd : (∏ g : L ≃ₐ[RatFunc ℂ] L, (X - C (g (yL L)))) ∣
      (minpoly (RatFunc ℂ) (yL L)).map (algebraMap (RatFunc ℂ) L) := by
    refine Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C (gal_inj L)) fun g => ?_
    rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap,
      show g (yL L) = (g : L →ₐ[RatFunc ℂ] L) (yL L) from rfl, aeval_algHom_apply, minpoly.aeval, map_zero]
  have h1 : (minpoly (RatFunc ℂ) (yL L)).natDegree = Module.finrank (RatFunc ℂ) L := by
    rw [(pb L).finrank]; exact (pb L).natDegree_minpoly
  refine eq_of_monic_of_dvd_of_natDegree_le hm ((minpoly.monic (Algebra.IsIntegral.isIntegral _)).map _)
    hdvd (le_of_eq ?_)
  rw [natDegree_map, h1, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

theorem exists_bezout_minpoly_derivative : ∃ (A B : ℂ[X][X]) (D2 : ℂ[X]), D2 ≠ 0 ∧ A * PrimitiveElementMinpoly L + B * derivative (PrimitiveElementMinpoly L) = C D2 := by
  have hs : (minpoly (RatFunc ℂ) (yL L)).Separable := Algebra.IsSeparable.isSeparable (RatFunc ℂ) (yL L)
  obtain ⟨a, b, hab⟩ := hs
  obtain ⟨s, hs, hsa⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) a
  obtain ⟨t, ht, htb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) b
  refine ⟨C t * IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) a,
    C s * IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) b, s * t,
    mul_ne_zero (nonZeroDivisors.ne_zero hs) (nonZeroDivisors.ne_zero ht), ?_⟩
  apply map_injective (algebraMap ℂ[X] (RatFunc ℂ)) (RatFunc.algebraMap_injective ℂ)
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    map_C, map_C, map_C, hsa, htb, ← derivative_map, primitivePolynomial_map_eq_minpoly, smul_poly, smul_poly, map_mul, C_mul]
  linear_combination (C (algebraMap ℂ[X] (RatFunc ℂ) s) * C (algebraMap ℂ[X] (RatFunc ℂ) t)) * hab

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.IntegralClosureInertia
