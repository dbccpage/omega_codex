import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.PlacesEulerProducts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyPlaceSets
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.CayleyRelation

theorem main : NumberFieldPlaces.St_q3 → St_sets := by
  intro hq3 k K _ _ _ _ _ Bk BK
  have hund : ∀ (N : ℕ) (w' : Pl K), (N : 𝓞 K) ∈ w'.asIdeal ↔ (N : 𝓞 k) ∈ (w'.under (𝓞 k)).asIdeal := fun N w' => by
    rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_natCast]
  have hne : ∀ {F : Type} [Field F] [NumberField F] (u : Pl F), 0 < Ideal.absNorm u.asIdeal := fun u => by
    have := HeightOneSpectrum.one_lt_absNorm u; omega
  set A : ℕ := ∏ u ∈ Bk, Ideal.absNorm u.asIdeal with hA
  set A' : ℕ := ∏ w' ∈ BK, Ideal.absNorm w'.asIdeal with hA'
  have hApos : 0 < A := Finset.prod_pos fun u _ => hne u
  have hA'pos : 0 < A' := Finset.prod_pos fun u _ => hne u
  have hM2 : 2 ≤ 2 * A * A' := by
    have : 2 * 1 * 1 ≤ 2 * A * A' := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hApos) hA'pos
    omega
  have hM0 : 2 * A * A' ≠ 0 := by omega
  obtain ⟨T, hT, _⟩ := hq3 k ((2 * A * A' : ℕ) : 𝓞 k) (by exact_mod_cast hM0)
  obtain ⟨T', hT', _⟩ := hq3 K ((2 * A * A' : ℕ) : 𝓞 K) (by exact_mod_cast hM0)
  refine ⟨2 * A * A', T, T', ⟨hM2, hT⟩, ⟨hM2, hT'⟩, fun w => by rw [hT', hT, hund], fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun u : Pl k => Ideal.absNorm u.asIdeal) hu
    have : 2 * A * A' = Ideal.absNorm u.asIdeal * (2 * c * A') := by rw [hA, hc]; ring
    rw [hT, this, Nat.cast_mul]; exact u.asIdeal.mul_mem_right _ (Ideal.absNorm_mem _)
  · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun u : Pl K => Ideal.absNorm u.asIdeal) hu
    have : 2 * A * A' = Ideal.absNorm u.asIdeal * (2 * A * c) := by rw [hA', hc]; ring
    rw [hT', this, Nat.cast_mul]; exact u.asIdeal.mul_mem_right _ (Ideal.absNorm_mem _)

end GeneralLinearForms.Proofs₂.CayleyPlaceSets
