import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExponentBoundQuadraticField
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound

theorem exP {R : Type} [CommRing R] (P : Ideal R) (hP : P.IsPrime) : ∀ N : ℕ, 1 < N → (N : R) ∈ P → ∃ p : ℕ, p.Prime ∧ (p : R) ∈ P := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro h1 hN
    by_cases hp : N.Prime
    · exact ⟨N, hp, hN⟩
    · have hm : N.minFac.Prime := Nat.minFac_prime (by omega)
      obtain ⟨d, hd⟩ := Nat.minFac_dvd N
      have hN' : ((N.minFac : R) * (d : R)) ∈ P := by rw [← Nat.cast_mul, ← hd]; exact hN
      rcases hP.mem_or_mem hN' with h | h
      · exact ⟨_, hm, h⟩
      · have h2 := hm.two_le
        have hd0 : d ≠ 0 := fun h0 => by rw [h0, mul_zero] at hd; omega
        have hd1 : d ≠ 1 := fun h0 => by rw [h0, mul_one] at hd; exact hp (hd ▸ hm)
        have hlt : d < N := by
          calc d = 1 * d := (one_mul d).symm
            _ < N.minFac * d := Nat.mul_lt_mul_of_pos_right hm.one_lt (Nat.pos_of_ne_zero hd0)
            _ = N := hd.symm
        exact ih d hlt (by omega) h

variable {F : Type} [Field F] [NumberField F]

theorem norm_nat (p : ℕ) : Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ Module.finrank ℚ F := by
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]

theorem placeOf (x : 𝓞 F) (p : ℕ) (hp : p.Prime) (hx : Ideal.absNorm (Ideal.span {x}) = p) :
    ∃ w : Pl F, w.asIdeal = Ideal.span {x} ∧ ∀ w' : Pl F, x ∈ w'.asIdeal → w' = w := by
  have hpr : (Ideal.span {x}).IsPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [hx]; exact hp.prime.irreducible)
  have hne : Ideal.span {x} ≠ ⊥ := fun h => by rw [h, Ideal.absNorm_bot] at hx; exact hp.ne_zero hx.symm
  refine ⟨⟨Ideal.span {x}, hpr, hne⟩, rfl, fun w' hw' => ?_⟩
  apply HeightOneSpectrum.ext
  have hmax : (Ideal.span {x}).IsMaximal := hpr.isMaximal hne
  exact (hmax.eq_of_le w'.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hw')).symm

theorem exists_prime_absNorm_eq_and_not_isSquare (h1 : Module.finrank ℚ F = 1) (v : Pl F) : ∃ p : ℕ, p.Prime ∧ (∀ u : Pl F, (p : 𝓞 F) ∈ u.asIdeal ↔ u = v) ∧ Ideal.absNorm v.asIdeal = p ∧ ¬ IsSquare (((p : 𝓞 F) : F)) := by
  obtain ⟨p, hp, hpv⟩ := exP v.asIdeal v.isPrime (Ideal.absNorm v.asIdeal) (HeightOneSpectrum.one_lt_absNorm v) (Ideal.absNorm_mem _)
  have hn : Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p := by rw [norm_nat, h1, pow_one]
  obtain ⟨w, hw, huq⟩ := placeOf (p : 𝓞 F) p hp hn
  have hvw : v = w := huq v hpv
  refine ⟨p, hp, fun u => ⟨fun h => (huq u h).trans hvw.symm, fun h => h ▸ hpv⟩, by rw [hvw, hw, hn], ?_⟩
  rintro ⟨x, hx⟩
  have hint : IsIntegral ℤ x := by
    refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
    rw [pow_two, ← hx]; exact (p : 𝓞 F).2
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 F, (y : F) = x := ⟨⟨x, hint⟩, rfl⟩
  have e : y ^ 2 = (p : 𝓞 F) := by
    apply NumberField.RingOfIntegers.ext
    rw [show ((y ^ 2 : 𝓞 F) : F) = (y : F) ^ 2 from map_pow (algebraMap (𝓞 F) F) y 2, hy, pow_two, ← hx]
  have h2 : Ideal.absNorm (Ideal.span {y}) ^ 2 = p := by
    rw [← map_pow, Ideal.span_singleton_pow, e, hn]
  have h3 : Ideal.absNorm (Ideal.span {y}) ∣ p := ⟨_, by rw [← h2, pow_two]⟩
  rcases (Nat.dvd_prime hp).1 h3 with h | h
  · rw [h, one_pow] at h2; exact hp.one_lt.ne h2
  · rw [h, pow_two] at h2
    have := hp.one_lt
    nlinarith

end GeneralLinearForms.Proofs₂.ExponentBoundQuadraticField
