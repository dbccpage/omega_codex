import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField IsDedekindDomain RamanujanSelberg

namespace GeneralLinearForms.Proofs₂.CyclotomicExtensionTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.RecurrencesAndSeparation

theorem main : St_pt → CyclotomicPlaceDegrees → CyclotomicDegreeOnePlaceExists := by
  intro hpt hcy F K F' K' _ _ _ _ _ _ _ _ _ _ _ _ _ m N S v hSq hOv hv hm
  obtain ⟨_, _, hc1, hc2⟩ := hSq
  have hm0 : m ≠ 0 := by
    rintro rfl
    have h1 : Ideal.absNorm v.asIdeal = 1 := by omega
    exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  have : NeZero m := ⟨hm0⟩
  obtain ⟨v', hv'⟩ := (hpt K K').1 v
  obtain ⟨h1, h2, h3⟩ := hcy F K F' K' m N S hOv v hv hm.symm v' hv'
  refine ⟨N * (discr K').natAbs, Dvd.intro _ rfl, ?_, ?_, v', hv', h3, h1, h2⟩
  · exact Nat.mul_ne_zero hOv.1 (Int.natAbs_ne_zero.mpr (discr_ne_zero K'))
  · push_cast
    exact mul_dvd_mul (dvd_of_mul_right_dvd hOv.2.1) ((dvd_abs _ _).mpr dvd_rfl)

end GeneralLinearForms.Proofs₂.CyclotomicExtensionTheorem
