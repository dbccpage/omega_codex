import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.NormOrder

namespace PadicSections
namespace G

open PadicSections.H PadicSections.B IsDedekindDomain

section
variable {O R : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing R] [IsDedekindDomain R] [Algebra O R] [Module.Finite O R]
  [Module.IsTorsionFree O R]

attribute [local instance] fractionRingAlgebraOverValuationRing

theorem span_intNorm_eq_maximalIdeal_pow₂ [Algebra.IsSeparable (FractionRing O) (FractionRing R)] {x : R}
    (hx : x ≠ 0) :
    Ideal.span {Algebra.intNorm O R x} = IsLocalRing.maximalIdeal O ^
      (∑ᶠ v : HeightOneSpectrum R, v.asIdeal.inertiaDeg O * LNormC_c v x) := by
  have hI : Ideal.span {x} ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  set s := (Ideal.finite_factors hI).toFinset
  rw [← Ideal.relNorm_singleton, ← Ideal.finprod_heightOneSpectrum_factorization hI]
  have e1 := MonoidHom.map_finprod (Ideal.relNorm O (S := R)).toMonoidHom (Ideal.hasFiniteMulSupport hI)
  erw [e1]
  have e3 : ∀ v : HeightOneSpectrum R, (Ideal.relNorm O (S := R)).toMonoidHom
      (v.maxPowDividing (Ideal.span {x})) =
        IsLocalRing.maximalIdeal O ^ (v.asIdeal.inertiaDeg O * LNormC_c v x) := by
    intro v
    have := v.isMaximal
    have := LNormC_liesOver (O := O) v
    change Ideal.relNorm O (v.maxPowDividing (Ideal.span {x})) = _
    rw [HeightOneSpectrum.maxPowDividing, map_pow,
      relNorm_eq_pow_inertiaDeg O R v.asIdeal (IsLocalRing.maximalIdeal O), ← pow_mul]
    rfl
  rw [finprod_congr e3]
  rw [finprod_eq_prod_of_mulSupport_subset (s := s), finsum_eq_sum_of_support_subset (s := s),
    Finset.prod_pow_eq_pow_sum]
  · intro v hv
    apply LNormC_supp hx v
    intro h0
    apply hv
    simp [h0]
  · intro v hv
    apply LNormC_supp hx v
    intro h0
    apply hv
    simp [h0]

end

end G
end PadicSections
