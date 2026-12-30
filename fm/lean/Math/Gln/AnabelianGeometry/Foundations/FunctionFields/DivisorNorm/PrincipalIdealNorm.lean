import Mathlib

namespace PadicSections
namespace H

open IsDedekindDomain IsLocalRing

section

variable {O R : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing R] [IsDedekindDomain R] [Algebra O R] [Module.Finite O R]
  [Module.IsTorsionFree O R]

noncomputable def LNormC_c (v : HeightOneSpectrum R) (x : R) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {x})).factors

theorem LNormC_liesOver (v : HeightOneSpectrum R) : v.asIdeal.LiesOver (maximalIdeal O) := by
  have := v.isMaximal
  have : (v.asIdeal.under O).IsMaximal := inferInstance
  exact ⟨(IsLocalRing.eq_maximalIdeal this).symm⟩

theorem LNormC_supp {x : R} (hx : x ≠ 0) :
    ∀ v : HeightOneSpectrum R, LNormC_c v x ≠ 0 →
      v ∈ (Ideal.finite_factors (I := Ideal.span {x})
        (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])).toFinset := by
  intro v hv
  have hI : Ideal.span {x} ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  rw [Set.Finite.mem_toFinset]
  exact (Associates.count_ne_zero_iff_dvd hI v.irreducible).1 hv

variable [PerfectField (FractionRing O)]

theorem LNormC_norm {x : R} (hx : x ≠ 0)
    (h1 : ∀ v : HeightOneSpectrum R, v.asIdeal.inertiaDeg O = 1) :
    Ideal.span {Algebra.intNorm O R x} = maximalIdeal O ^ (∑ᶠ v, LNormC_c v x) := by
  have hI : Ideal.span {x} ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  set s := (Ideal.finite_factors hI).toFinset
  rw [← Ideal.relNorm_singleton, ← Ideal.finprod_heightOneSpectrum_factorization hI]
  have e1 := MonoidHom.map_finprod (Ideal.relNorm O (S := R)).toMonoidHom (Ideal.hasFiniteMulSupport hI)
  erw [e1]
  have e2 : ∀ v : HeightOneSpectrum R,
      Ideal.relNorm O (v.maxPowDividing (Ideal.span {x})) = maximalIdeal O ^ LNormC_c v x := by
    intro v
    have := v.isMaximal
    have := LNormC_liesOver (O := O) v
    rw [HeightOneSpectrum.maxPowDividing, map_pow,
      Ideal.relNorm_eq_pow_of_isMaximal v.asIdeal (maximalIdeal O), h1 v, pow_one]
    rfl
  have e3 : ∀ v : HeightOneSpectrum R, (Ideal.relNorm O (S := R)).toMonoidHom
      (v.maxPowDividing (Ideal.span {x})) = maximalIdeal O ^ LNormC_c v x := e2
  rw [finprod_congr e3]
  rw [finprod_eq_prod_of_mulSupport_subset (s := s), finsum_eq_sum_of_support_subset (s := s),
    Finset.prod_pow_eq_pow_sum]
  · intro v hv
    exact LNormC_supp hx v hv
  · intro v hv
    apply LNormC_supp hx v
    intro h0
    apply hv
    simp [h0]

theorem LNormC_norm_eq {x : R} (hx : x ≠ 0)
    (h1 : ∀ v : HeightOneSpectrum R, v.asIdeal.inertiaDeg O = 1) {ϖ : O} (hϖ : Irreducible ϖ) :
    ∃ u : Oˣ, ϖ ^ (∑ᶠ v, LNormC_c v x) * u = Algebra.intNorm O R x := by
  have h := LNormC_norm hx h1
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, eq_comm,
    Ideal.span_singleton_eq_span_singleton] at h
  exact h

end

end H
end PadicSections
