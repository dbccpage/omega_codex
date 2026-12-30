import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorOfNorm.PrincipalIdealNorm

namespace PadicSections
namespace G

open PadicSections.H PadicSections.B IsDedekindDomain

section

variable {K F' F : Type} [Field K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
  [Algebra F' F] [IsScalarTower K F' F] [FiniteDimensional F' F] [Algebra.IsSeparable F' F]
  (P : HPlace K F') [Algebra P.1 F] [IsScalarTower P.1 F' F] [IsDiscreteValuationRing P.1]

attribute [local instance] isDedekindDomain_integralClosure_place₂ isFractionRing_integralClosure_place₂ finite_integralClosure_place₃ isTorsionFree_integralClosure_place fractionRingAlgebraOverValuationRing

open Classical in
noncomputable def ResidueDegreeAbovePlace (Q : HPlace K F) : ℕ :=
  if h : LNormA_res (F' := F') Q = P then (HeightOnePrimeOfPlaceAbove₂ P Q h).asIdeal.inertiaDeg P.1 else 0

theorem residueDegreeAbovePlace_v (v : HeightOneSpectrum (integralClosure P.1 F)) :
    ResidueDegreeAbovePlace P (PlaceAboveOfHeightOnePrime₂ P v) = v.asIdeal.inertiaDeg P.1 := by
  rw [ResidueDegreeAbovePlace, dif_pos (restrict_heightOne_valuationSubring P v), heightOnePrimeOfPlaceAbove₂_Q]

theorem valuation_norm_eq_pow_finsum_inertiaDeg {t : F'} (ht : IsUnif P t)
    (z : integralClosure P.1 F) (hz : z ≠ 0) :
    P.1.valuation (Algebra.norm F' (algebraMap (integralClosure P.1 F) F z)) =
      P.1.valuation t ^ (∑ᶠ v : HeightOneSpectrum (integralClosure P.1 F),
        v.asIdeal.inertiaDeg P.1 * LNormC_c v z) := by
  have : Algebra.IsSeparable (FractionRing P.1) (FractionRing (integralClosure P.1 F)) := by
    refine Algebra.IsSeparable.of_equiv_equiv (FractionRing.algEquiv P.1 F').symm.toRingEquiv
      (FractionRing.algEquiv (integralClosure P.1 F) F).symm.toRingEquiv ?_
    ext _
    exact IsFractionRing.algEquiv_commutes (FractionRing.algEquiv P.1 F').symm
      (FractionRing.algEquiv (integralClosure P.1 F) F).symm _
  have h := span_intNorm_eq_maximalIdeal_pow₂ (O := P.1) (R := integralClosure P.1 F) hz
  rw [(LNormB_irr P ht).maximalIdeal_eq, Ideal.span_singleton_pow, eq_comm,
    Ideal.span_singleton_eq_span_singleton] at h
  obtain ⟨u, hu⟩ := h
  rw [← Algebra.algebraMap_intNorm (A := P.1) (K := F') (L := F), ← hu, map_mul, map_pow,
    map_mul, map_pow]
  have hu1 : P.1.valuation (algebraMap P.1 F' (u : P.1)) = 1 := ValuationSubring.valuation_unit _ u
  rw [hu1, mul_one]
  rfl

theorem divisor_div_apply_of_place_above (hU : ∀ Q : HPlace K F, ∃ t : F, IsUnif Q t) (D : HDiv K F)
    (x y : integralClosure P.1 F) (hx : x ≠ 0) (hy : y ≠ 0)
    (hD : IsDivOf K F (algebraMap (integralClosure P.1 F) F x / algebraMap (integralClosure P.1 F) F y) D)
    (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P) :
    D Q = (LNormC_c (HeightOnePrimeOfPlaceAbove₂ P Q hQ) x : ℤ) - LNormC_c (HeightOnePrimeOfPlaceAbove₂ P Q hQ) y := by
  obtain ⟨tQ, htQ⟩ := hU Q
  have h1 := hD Q tQ htQ
  have hv0 : Q.1.valuation tQ ≠ 0 := Voc_unif_ne_zero Q htQ
  rw [map_div₀, order_eq_multiplicity_at_place_above P Q hQ htQ x hx, order_eq_multiplicity_at_place_above P Q hQ htQ y hy, ← zpow_natCast,
    ← zpow_natCast, ← zpow_sub₀ hv0] at h1
  exact (zpow_right_injective₀ (zero_lt_iff.2 hv0) (ne_of_lt htQ.1) h1).symm

end

end G
end PadicSections
