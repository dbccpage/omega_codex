import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.DistinctConstituents
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.entLocA

section
variable {k K : Type} [Field k] [Field K] [NumberField k] [NumberField K] [Algebra k K]

theorem q_eq (v : RamanujanSelberg.Pl K) : (LocalCorrespondence.lf v).q = Ideal.absNorm v.asIdeal := rfl

theorem q_primePow (v : RamanujanSelberg.Pl K) : ∃ (p : ℕ) (l : ℕ), p.Prime ∧ 1 ≤ l ∧ (LocalCorrespondence.lf v).q = p ^ l ∧
    (p : 𝓞 k) ∈ (v.under (𝓞 k)).asIdeal := by
  obtain ⟨p, n, hn, hpP, hp, he⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  refine ⟨p, n, hp, hn, by rw [q_eq, he], ?_⟩
  rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_natCast]
  exact hpP

theorem over_finite (W : Finset (RamanujanSelberg.Pl k)) : {v : RamanujanSelberg.Pl K | v.under (𝓞 k) ∈ W}.Finite := by
  set P : ℕ := ∏ w ∈ W, Ideal.absNorm w.asIdeal with hP
  have hP0 : P ≠ 0 := by
    rw [hP, Finset.prod_ne_zero_iff]
    intro w _
    exact (Nat.lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm w)).ne'
  have hI : Ideal.span {(P : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hP0
  refine (Ideal.finite_factors hI).subset fun v hv => ?_
  simp only [Set.mem_setOf_eq] at hv ⊢
  rw [Ideal.dvd_span_singleton]
  have hw : ((Ideal.absNorm (v.under (𝓞 k)).asIdeal : ℕ) : 𝓞 k) ∈ (v.under (𝓞 k)).asIdeal :=
    Ideal.absNorm_mem _
  rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_natCast] at hw
  have hd : Ideal.absNorm (v.under (𝓞 k)).asIdeal ∣ P := Finset.dvd_prod_of_mem _ hv
  obtain ⟨c, hc⟩ := hd
  rw [hc, Nat.cast_mul]
  exact v.asIdeal.mul_mem_right _ hw

end
end ArtinGaloisProofs.entLocA
