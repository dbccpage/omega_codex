import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.HermiteCosets

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckePadicBasics
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ClassicalHecke IsDedekindDomain.HeightOneSpectrum Rat.HeightOneSpectrum

theorem val (w : Pl ℚ) (t : ℤ) : Valued.v (t : w.adicCompletion ℚ) = w.intValuation (t : 𝓞 ℚ) := by
  have h := w.valuedAdicCompletion_eq_valuation (K := ℚ) (t : 𝓞 ℚ)
  rw [valuation_of_algebraMap] at h
  rw [← h]
  congr 1
  simp

theorem main : AdelicAnalysis.St_bas → ClassicalHecke.RatFinitePlacesPrimes → ClassicalHecke.St_q3 := by
  intro hB hq3a v p hp hq
  have B := hB ℚ
  have hI : ∀ t : ℤ, (t : 𝓞 ℚ) ∈ v.asIdeal ↔ (p : ℤ) ∣ t := by
    intro t
    rw [Int.natCast_dvd, ← hq3a.2.2 v p hp hq]
    rcases Int.natAbs_eq t with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  have hle : ∀ (w : Pl ℚ) (t : ℤ), ‖(t : w.adicCompletion ℚ)‖ ≤ 1 := by
    intro w t
    refine (B.nrm w _).1.2 ?_
    rw [mem_adicCompletionIntegers, val]
    exact w.intValuation_le_one _
  have h1 : ∀ (w : Pl ℚ) (t : ℤ), ‖(t : w.adicCompletion ℚ)‖ = 1 ↔ (t : 𝓞 ℚ) ∉ w.asIdeal := by
    intro w t
    have h := (B.nrm w (t : w.adicCompletion ℚ)).2.1 0
    simp only [neg_zero, zpow_zero, WithZero.exp_zero] at h
    rw [← h, val, ← intValuation_lt_one_iff_mem, not_lt]
    exact ⟨fun h => h.ge, fun h => le_antisymm (w.intValuation_le_one _) h⟩
  have hspan : v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
    ext x
    obtain ⟨z, rfl⟩ : ∃ z : ℤ, (z : 𝓞 ℚ) = x := ⟨Rat.ringOfIntegersEquiv x, by
      rw [← map_intCast Rat.ringOfIntegersEquiv.symm, Int.cast_id]; exact RingEquiv.symm_apply_apply _ _⟩
    rw [hI, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨(s : 𝓞 ℚ), by push_cast; rfl⟩
    · intro h
      refine (hI z).1 ?_
      obtain ⟨s, hs⟩ := h
      rw [hs]
      exact Ideal.mul_mem_right _ _ ((hq3a.2.2 v p hp hq p).2 dvd_rfl)
  have hp0 : (p : 𝓞 ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hvp : Valued.v (p : v.adicCompletion ℚ) = WithZero.exp (-1 : ℤ) := by
    have h := val v (p : ℤ)
    rw [Int.cast_natCast, Int.cast_natCast, intValuation_singleton v hp0 hspan] at h
    exact h
  have hpK : (p : v.adicCompletion ℚ) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hvp; exact WithZero.exp_ne_zero hvp.symm
  have key : ∀ m : ℕ, natGenerator v ∣ m ↔ p ∣ m := fun m => by
    rw [natGenerator_dvd_iff, ← hq3a.2.2 v p hp hq m, ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) m, Ideal.apply_mem_of_equiv_iff]
  have hPp : p = ((primesEquiv v : Nat.Primes) : ℕ) := Nat.dvd_antisymm ((key _).1 dvd_rfl) ((key p).2 dvd_rfl)
  have : Fact (Nat.Prime ((primesEquiv v : Nat.Primes) : ℕ)) := ⟨(primesEquiv v).2⟩
  refine ⟨⟨Units.mk0 _ hpK, rfl, hvp⟩, fun w hw => ?_, fun t => ⟨hle v t, by rw [h1, hI]⟩, ?_, ?_⟩
  · have h := h1 w (p : ℤ)
    rw [Int.cast_natCast, Int.cast_natCast] at h
    refine h.2 fun hmem => hw ?_
    have hle' : v.asIdeal ≤ w.asIdeal := by rw [hspan, Ideal.span_singleton_le_iff_mem]; exact hmem
    exact (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hle')).symm
  · intro e r
    rw [hPp]
    have h := PadicInt.appr_spec e ((adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv r)
    rw [Ideal.mem_span_singleton] at h
    refine ⟨((adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv r).appr e, PadicInt.appr_lt _ e, (map_dvd_iff (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).1 ?_⟩
    rw [map_sub, map_natCast, map_natCast, Nat.cast_pow]
    exact h
  · intro e t h
    rw [hPp] at h ⊢
    have h2 := map_dvd (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv h
    rw [map_natCast, map_intCast, Nat.cast_pow, PadicInt.pow_p_dvd_int_iff] at h2
    rw [Nat.cast_pow]
    exact h2

end GeneralLinearForms.Proofs₂.HeckePadicBasics
