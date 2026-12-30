import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.HermiteCosets

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RationalPrimes
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalHecke IsDedekindDomain.HeightOneSpectrum Rat.HeightOneSpectrum

theorem key (v : Pl ℚ) (m : ℕ) : (m : 𝓞 ℚ) ∈ v.asIdeal ↔ natGenerator v ∣ m := by
  rw [natGenerator_dvd_iff, ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) m, Ideal.apply_mem_of_equiv_iff]

theorem keyZ (v : Pl ℚ) (t : ℤ) : (t : 𝓞 ℚ) ∈ v.asIdeal ↔ (natGenerator v : ℤ) ∣ t := by
  rw [Int.natCast_dvd, ← key]
  rcases Int.natAbs_eq t with h | h
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp

theorem span (v : Pl ℚ) : v.asIdeal = Ideal.span {((natGenerator v : ℕ) : 𝓞 ℚ)} := by
  ext x
  obtain ⟨z, rfl⟩ : ∃ z : ℤ, (z : 𝓞 ℚ) = x := ⟨Rat.ringOfIntegersEquiv x, by
    rw [← map_intCast Rat.ringOfIntegersEquiv.symm, Int.cast_id]; exact RingEquiv.symm_apply_apply _ _⟩
  rw [keyZ, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨(s : 𝓞 ℚ), by push_cast; rfl⟩
  · intro h
    refine (keyZ v z).1 ?_
    obtain ⟨s, hs⟩ := h
    rw [hs]
    exact Ideal.mul_mem_right _ _ ((key v _).2 dvd_rfl)

theorem residueCard_eq_natGenerator (v : Pl ℚ) : q v = (natGenerator v : ℕ) := by
  unfold q
  congr 1
  rw [span v, Ideal.absNorm_span_singleton]
  have h : ((natGenerator v : ℕ) : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) (natGenerator v : ℤ) := by simp
  rw [h, Algebra.norm_algebraMap, RingOfIntegers.rank, Module.finrank_self, pow_one, Int.natAbs_natCast]

theorem main : ClassicalHecke.RatFinitePlacesPrimes := by
  refine ⟨fun p hp => ⟨primesEquiv.symm ⟨p, hp⟩, ?_⟩, fun v => ⟨natGenerator v, prime_natGenerator v, residueCard_eq_natGenerator v⟩, fun v p _ hq N => ?_⟩
  · rw [residueCard_eq_natGenerator]
    have h : (primesEquiv (primesEquiv (R := 𝓞 ℚ).symm ⟨p, hp⟩) : Nat.Primes) = ⟨p, hp⟩ := Equiv.apply_symm_apply _ _
    exact congrArg (fun x : Nat.Primes => ((x : ℕ) : ℝ)) h
  · rw [residueCard_eq_natGenerator] at hq
    rw [key, Nat.cast_injective hq]

end GeneralLinearForms.Proofs₂.RationalPrimes
