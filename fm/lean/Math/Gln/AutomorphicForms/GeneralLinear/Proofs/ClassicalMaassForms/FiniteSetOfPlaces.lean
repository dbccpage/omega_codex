import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation

open NumberField RamanujanSelberg IsDedekindDomain
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassFiniteSetOfPlaces
open GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalForms

theorem main : ConverseTheoremPreliminaries.St_base → St_fS := by
  intro hb N hN
  have hI : Ideal.span {(N : 𝓞 ℚ)} ≠ 0 := by
    simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hN
  refine ⟨(Ideal.finite_factors hI).toFinset, fun v => ⟨?_, fun hv => ?_⟩⟩
  · simp [Ideal.dvd_span_singleton]
  · have hv' : (N : 𝓞 ℚ) ∉ v.asIdeal := by
      simpa [Ideal.dvd_span_singleton] using hv
    have h1 : Valued.v (N : v.adicCompletion ℚ) = 1 := by
      have e0 := v.valuedAdicCompletion_eq_valuation' (algebraMap (𝓞 ℚ) ℚ (N : 𝓞 ℚ))
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff.2 hv'] at e0
      rw [← e0]
      congr 1
      exact ((map_natCast (algebraMap ℚ (v.adicCompletion ℚ)) N).symm.trans (by rw [map_natCast (algebraMap (𝓞 ℚ) ℚ)]; rfl))
    have := (((hb.bas ℚ).nrm v (N : v.adicCompletion ℚ)).2.1 0).1 (by simpa using h1)
    simpa using this

end GeneralLinearForms.Proofs₂.MaassFiniteSetOfPlaces
