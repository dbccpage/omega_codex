import Gln.AutomorphicForms.GeneralLinear.FieldFamilies.TowerLiftsInductions

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.FieldFamilyTwoPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.FieldsTogether GeneralLinearForms.WeakTransferTowers GeneralLinearForms.FieldFamilies

def pr {k : Type} [Field k] [NumberField k] (B : Finset (Pl k)) : ℕ := ∏ v ∈ B, Ideal.absNorm v.asIdeal

lemma placeProduct_ne_zero {k : Type} [Field k] [NumberField k] (B : Finset (Pl k)) : pr B ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun v _ h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

lemma mem_of {k : Type} [Field k] [NumberField k] (B : Finset (Pl k)) (N : ℕ) (h : pr B ∣ N) (v : Pl k) (hv : v ∈ B) :
    (N : 𝓞 k) ∈ v.asIdeal := by
  obtain ⟨c, rfl⟩ := (Finset.dvd_prod_of_mem (fun v : Pl k => Ideal.absNorm v.asIdeal) hv).trans h
  rw [Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)

theorem main : RecurrencesAndSeparation.PlacesOverLevelProperties → St_two := by
  rintro ⟨h1, h2, h3, -, -⟩ k K _ _ _ _ _ B B'
  have hd : (6 * discr K : ℤ) ∣ ((6 * (discr K).natAbs * pr B * pr B' : ℕ) : ℤ) := by
    push_cast
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (mul_dvd_mul_left _ ((dvd_abs _ _).2 dvd_rfl)) _) _
  have hN : 6 * (discr K).natAbs * pr B * pr B' ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Int.natAbs_ne_zero.2 (discr_ne_zero K))) (placeProduct_ne_zero B)) (placeProduct_ne_zero B')
  obtain ⟨S, hS⟩ := h1 k _ hN (h2 k K _ hd)
  obtain ⟨S', hS'⟩ := h1 K _ hN hd
  refine ⟨_, S, S', hS, hS', fun v hv => (hS.2.2 v).2 (mem_of B _ ?_ v hv), fun v hv => (hS'.2.2 v).2 (mem_of B' _ ?_ v hv), h3 k K _ S S' hS hS'⟩
  · exact Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _
  · exact Dvd.intro_left _ rfl

end GeneralLinearForms.Proofs₂.FieldFamilyTwoPlaces
