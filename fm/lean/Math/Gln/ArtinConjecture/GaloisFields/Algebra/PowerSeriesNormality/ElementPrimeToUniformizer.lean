import Mathlib
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.TensorPowerSeriesReduced

theorem eq_zero_of_forall_uniformizer_pow_dvd {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
    (hϖ : Irreducible ϖ) {c : O} (h : ∀ n : ℕ, ϖ ^ n ∣ c) : c = 0 := by
  by_contra hc
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hϖ
  obtain ⟨e, he⟩ := h (k + 1)
  have h1 : (u : O) * ϖ ^ k = ϖ * e * ϖ ^ k := by rw [← hu, he]; ring
  have h2 : (u : O) = ϖ * e := mul_right_cancel₀ (pow_ne_zero k hϖ.ne_zero) h1
  exact hϖ.not_isUnit (isUnit_of_dvd_unit (Dvd.intro e h2.symm) u.isUnit)

theorem exists_prime_to (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (d : ℕ)
    (P : Ideal (MvPowerSeries (Fin d) O)) [hPp : P.IsPrime] (hP : P ≠ ⊥)
    (hn : ¬ (IsLocalRing.maximalIdeal O).map (MvPowerSeries.C : O →+* MvPowerSeries (Fin d) O) ≤ P) :
    ∃ g ∈ P, g ∉ (IsLocalRing.maximalIdeal O).map (MvPowerSeries.C : O →+* MvPowerSeries (Fin d) O) := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hM : (IsLocalRing.maximalIdeal O).map (MvPowerSeries.C : O →+* MvPowerSeries (Fin d) O) =
      Ideal.span {MvPowerSeries.C ϖ} := by
    rw [hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  rw [hM] at hn ⊢
  have hC : MvPowerSeries.C ϖ ∉ P := fun h => hn ((Ideal.span_singleton_le_iff_mem P).mpr h)
  by_contra hall
  push Not at hall
  obtain ⟨g0, hg0, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  have key : ∀ n : ℕ, ∃ h ∈ P, g0 = (MvPowerSeries.C ϖ) ^ n * h := by
    intro n
    induction n with
    | zero => exact ⟨g0, hg0, by simp⟩
    | succ n ih =>
      obtain ⟨h, hh, he⟩ := ih
      obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp (hall h hh)
      have hkP : k ∈ P := by
        have hm : k * MvPowerSeries.C ϖ ∈ P := hk ▸ hh
        rcases hPp.mem_or_mem hm with h1 | h1
        · exact h1
        · exact absurd h1 hC
      exact ⟨k, hkP, by rw [he, ← hk]; ring⟩
  obtain ⟨m, hm⟩ : ∃ m, MvPowerSeries.coeff m g0 ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hne (MvPowerSeries.ext fun m => by simpa using h0 m)
  apply hm
  apply eq_zero_of_forall_uniformizer_pow_dvd hϖ
  intro n
  obtain ⟨h, -, he⟩ := key n
  refine ⟨MvPowerSeries.coeff m h, ?_⟩
  rw [he, ← map_pow, MvPowerSeries.coeff_C_mul]

end ArtinGaloisProofs.TensorPowerSeriesReduced
