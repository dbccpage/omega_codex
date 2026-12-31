import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.PlaceNormsThird
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.NumberFieldPlaces

theorem main : St_q3 := by
  intro k _ _ α hα
  have hI : Ideal.span {α} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact hα
  have hfin := Ideal.finite_factors hI
  refine ⟨hfin.toFinset, fun v => ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
  · have hdvd : (∏ v ∈ hfin.toFinset, v.asIdeal) ∣ Ideal.span {α} := by
      apply Finset.prod_dvd_of_coprime
      · intro v _ w _ hvw
        apply Ideal.isCoprime_iff_sup_eq.mpr
        exact v.isMaximal.coprime_of_ne w.isMaximal
          (fun h => hvw (HeightOneSpectrum.ext h))
      · intro v hv
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv
        exact hv
    have h1 := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
    have h0 : Ideal.absNorm (Ideal.span {α}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI
    have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h1
    rw [map_prod] at h2
    simp only [q]
    exact_mod_cast h2

end GeneralLinearForms.Proofs₂.PlaceNormsThird
