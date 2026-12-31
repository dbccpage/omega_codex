import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.Places.PrimeOfEmbedding
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.Places.GaloisAction

namespace AbsoluteGrothendieck.FrobeniusInertiaGalois
open NumberField

variable {A Ω : Type} [Field A] [CharZero A] [NormedField Ω] [IsUltrametricDist Ω]

theorem exists_integers_mul_eq_of_norm_le_one [Algebra.IsAlgebraic ℚ A] (j : A →+* Ω) {p : ℕ} (h0 : p.Prime) (hp : ‖(p : Ω)‖ < 1)
    (c : A) (hc : ‖j c‖ ≤ 1) : ∃ a b : 𝓞 A, ‖j (b : A)‖ = 1 ∧ c * (b : A) = (a : A) := by
  let E := IntermediateField.adjoin ℚ {c}
  have : FiniteDimensional ℚ E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c)
  have : NumberField E := NumberField.of_module_finite ℚ E
  let j' : E →+* Ω := j.comp (algebraMap E A)
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 E) := ⟨primeOfEmbedding₂ j', primeOfEmbedding_isPrime _, primeOfEmbedding_ne_bot _ h0 hp⟩
  let x : E := ⟨c, IntermediateField.mem_adjoin_simple_self ℚ c⟩
  obtain ⟨n, ⟨d, hd⟩, h⟩ := v.exists_primeCompl_mul_eq_or_mul_eq (K := E) x
  have hd1 : ‖j (algebraMap E A (d : E))‖ = 1 := (not_mem_primeOfEmbedding_iff j' d).1 hd
  rcases h with h | h
  · exact ⟨algebraMap (𝓞 E) (𝓞 A) n, algebraMap (𝓞 E) (𝓞 A) d, hd1,
      (map_mul (algebraMap E A) x _).symm.trans (congrArg (algebraMap E A) h)⟩
  · have h' : c * algebraMap E A (n : E) = algebraMap E A (d : E) := by
      simpa using congrArg (algebraMap E A) h
    refine ⟨algebraMap (𝓞 E) (𝓞 A) d, algebraMap (𝓞 E) (𝓞 A) n, ?_, h'⟩
    have hn : ‖j (algebraMap E A (n : E))‖ ≤ 1 := norm_embedding_ringOfIntegers_le_one j' n
    refine le_antisymm hn ?_
    rw [← h', map_mul, norm_mul] at hd1
    rw [coe_algebraMap_ringOfIntegers]
    nlinarith [norm_nonneg (j c), norm_nonneg (j (algebraMap E A (n : E)))]

theorem pw_of_forall_smul_sub_pow_mem [Algebra.IsAlgebraic ℚ A] (j : A →+* Ω) {p : ℕ} (h0 : p.Prime) (hp : ‖(p : Ω)‖ < 1)
    {K : Type} [Field K] [Algebra K A] (σ : A ≃ₐ[K] A) (q : ℕ)
    (h : ∀ b : 𝓞 A, σ • b - b ^ q ∈ primeOfEmbedding₂ j) : actsAsResiduePow q j σ := by
  intro c hc
  obtain ⟨a, b, hb, hab⟩ := exists_integers_mul_eq_of_norm_le_one j h0 hp c hc
  have := primeOfEmbedding_isPrime j
  have hb' : b ∉ primeOfEmbedding₂ j := (not_mem_primeOfEmbedding_iff j b).2 hb
  have hbq : b ^ q ∉ primeOfEmbedding₂ j := fun hh => hb' (Ideal.IsPrime.mem_of_pow_mem this q hh)
  have hsb : σ • b ∉ primeOfEmbedding₂ j := fun hh => hbq (by simpa using (primeOfEmbedding₂ j).sub_mem hh (h b))
  have hnum : (σ • a - a ^ q) * b ^ q - a ^ q * (σ • b - b ^ q) ∈ primeOfEmbedding₂ j :=
    (primeOfEmbedding₂ j).sub_mem ((primeOfEmbedding₂ j).mul_mem_right _ (h a)) ((primeOfEmbedding₂ j).mul_mem_left _ (h b))
  rw [mem_primeOfEmbedding_iff₂] at hnum
  rw [not_mem_primeOfEmbedding_iff] at hbq hsb
  have e : (((σ • a - a ^ q) * b ^ q - a ^ q * (σ • b - b ^ q) : 𝓞 A) : A)
      = (σ c - c ^ q) * ((σ • b : 𝓞 A) : A) * ((b ^ q : 𝓞 A) : A) := by
    simp only [map_sub, map_mul, map_pow, coe_galois_smul_ringOfIntegers, ← hab]
    ring
  rw [e, map_mul, map_mul, norm_mul, norm_mul, hbq, hsb] at hnum
  simpa using hnum

theorem intCast_mem_prime_iff_dvd {B : Type} [CommRing B] (P : Ideal B) [hP : P.IsPrime] {p : ℕ} (h0 : p.Prime)
    (hp : (p : B) ∈ P) (n : ℤ) : (n : B) ∈ P ↔ (p : ℤ) ∣ n := by
  constructor
  · intro h
    by_contra hh
    obtain ⟨u, v, huv⟩ := (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 h0).irreducible).2 hh
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    have : (u : B) * p + v * n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → B) huv
    rw [← this]
    exact P.add_mem (P.mul_mem_left _ hp) (P.mul_mem_left _ h)
  · rintro ⟨k, rfl⟩
    push_cast
    exact P.mul_mem_right _ hp

theorem place_place [IsGalois ℚ A] [IsAlgClosed Ω] [CharZero Ω] {p : ℕ} (h0 : p.Prime)
    (hp : ‖(p : Ω)‖ < 1) (P : Ideal (𝓞 A)) [P.IsPrime] (hP : (p : 𝓞 A) ∈ P) :
    ∃ j : A →+* Ω, primeOfEmbedding₂ j = P := by
  let j0 : A →+* Ω := (IsAlgClosed.lift (R := ℚ) (S := A) (M := Ω)).toRingHom
  have := primeOfEmbedding_isPrime j0
  obtain ⟨g, hg⟩ := exists_galois_smul_mem_iff_of_primes_over (F := ℚ) P (primeOfEmbedding₂ j0) fun a => by
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, a = n := ⟨Rat.ringOfIntegersEquiv a, by
      apply Rat.ringOfIntegersEquiv.injective; simp⟩
    rw [map_intCast, intCast_mem_prime_iff_dvd P h0 hP, intCast_mem_prime_iff_dvd _ h0 (natCast_mem_primeOfEmbedding j0 hp)]
  exact ⟨j0.comp (g : A →+* A), Ideal.ext fun b => hg b⟩

end AbsoluteGrothendieck.FrobeniusInertiaGalois
