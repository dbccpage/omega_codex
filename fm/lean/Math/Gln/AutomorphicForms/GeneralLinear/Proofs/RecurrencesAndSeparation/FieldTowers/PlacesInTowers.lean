import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField IsDedekindDomain RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.PlacesInTowers
open GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.SatakeSystemBackground

theorem nrm (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (w : Pl K) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 F)).asIdeal ^ w.asIdeal.inertiaDeg (𝓞 F) := by
  have h1 : (w.under (𝓞 F)).asIdeal.IsMaximal := (w.under (𝓞 F)).isMaximal
  have h2 : w.asIdeal.IsMaximal := w.isMaximal
  have h3 : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  rw [← Ideal.inertiaDeg'_eq_inertiaDeg (w.under (𝓞 F)).asIdeal w.asIdeal]
  exact Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal (w.under (𝓞 F)).asIdeal
    (w.under (𝓞 F)).isPrime (w.under (𝓞 F)).ne_bot

theorem main : St_pt := by
  intro F K _ _ _ _ _
  refine ⟨fun v => ?_, fun w => ⟨nrm F K w, ?_⟩, fun w hp => ?_, ?_⟩
  · obtain ⟨Q, -, hQ, hQv⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 K) v.asIdeal ⊥
      (by rw [Ideal.under_def, Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K))]; exact bot_le)
    refine ⟨⟨Q, hQ, fun h => v.ne_bot ?_⟩, HeightOneSpectrum.ext hQv⟩
    rw [← hQv, h, Ideal.under_def, Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K))]
  · have := w.isPrime
    exact Ideal.inertiaDeg_pos w.asIdeal (𝓞 F)
  · have h := nrm F K w
    rw [h] at hp
    exact (Nat.Prime.eq_one_of_pow hp)
  · intro M _ _ _ _ _ u
    refine ⟨HeightOneSpectrum.ext (Ideal.under_under _), ?_⟩
    have : u.asIdeal.LiesOver (u.under (𝓞 K)).asIdeal := ⟨rfl⟩
    exact Ideal.inertiaDeg_tower (R := 𝓞 F) (u.under (𝓞 K)).asIdeal u.asIdeal

end GeneralLinearForms.Proofs₂.PlacesInTowers
