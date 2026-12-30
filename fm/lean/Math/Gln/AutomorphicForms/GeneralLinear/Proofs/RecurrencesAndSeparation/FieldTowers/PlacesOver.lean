import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField IsDedekindDomain RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.FieldTowerPlacesOver
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.RecurrencesAndSeparation

theorem main : PlacesOverLevelProperties := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k _ _ N hN hd
    have hI : Ideal.span {(N : 𝓞 k)} ≠ 0 := by
      simpa [Ideal.span_singleton_eq_bot] using hN
    have hf := Ideal.finite_factors hI
    refine ⟨hf.toFinset, hN, hd, fun v => ?_⟩
    simp [Ideal.dvd_span_singleton]
  · intro k K _ _ _ _ _ N h
    exact (mul_dvd_mul_left 6 (discr_dvd_discr k K)).trans h
  · intro k K _ _ _ _ _ N S S' h h' w
    rw [h'.2.2, h.2.2]
    change _ ↔ algebraMap (𝓞 k) (𝓞 K) (N : 𝓞 k) ∈ w.asIdeal
    rw [map_natCast]
  · intro k _ _ N N' S S' h h' hd v hv
    rw [h'.2.2]
    rw [h.2.2] at hv
    obtain ⟨c, rfl⟩ := hd
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hv
  · intro k _ _ N S h
    exact ⟨N, h.1, Or.inr (Or.inr (dvd_of_mul_left_dvd h.2.1)), h.2.2⟩

end GeneralLinearForms.Proofs₂.FieldTowerPlacesOver
