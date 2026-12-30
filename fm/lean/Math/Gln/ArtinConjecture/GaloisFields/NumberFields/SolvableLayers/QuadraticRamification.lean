import Gln.ArtinConjecture.GaloisFields.NumberFields.SolvableLayers.QuadraticFieldAbelian

set_option autoImplicit false
open NumberField IsDedekindDomain
open ArtinGalois.Data DworkFamily.St
noncomputable section
set_option linter.style.haveILetI false
namespace ArtinGaloisProofs.SolvableLayerTower
open ArtinGaloisProofs.DataTransportSubfield

theorem ramified (l : ℕ) (hl : l.Prime) (Q : Ideal Zb) [hQ : Q.IsMaximal] (hlQ : (l : Zb) ∈ Q) :
    ¬ (CharactersWithLocalConditions.Ine Q ⊓ CharactersWithLocalConditions.GaloisFixingSubgroupOfAlgebra ℚ ≤ CharactersWithLocalConditions.GaloisFixingSubgroupOfAlgebra ↥(sqrtF (l : ℚ))) := by
  intro h
  haveI := CharactersWithLocalConditions.nf (sqrtF (l : ℚ))
  have he := ((CharactersWithLocalConditions.dict ℚ ↥(sqrtF (l : ℚ)) Q).1).2 h
  set q := Q.under (𝓞 ↥(sqrtF (l : ℚ))) with hq
  haveI : q.IsPrime := Ideal.IsPrime.under _ Q
  rw [← ArtinGaloisProofs.SplitPrimesGaloisFields.ram_z] at he
  set p := q.under ℤ with hp
  have hlp : (l : ℤ) ∈ p := by
    show algebraMap ℤ _ (l : ℤ) ∈ q
    rw [map_natCast]
    show algebraMap (𝓞 ↥(sqrtF (l : ℚ))) Zb (l : 𝓞 ↥(sqrtF (l : ℚ))) ∈ Q
    rw [map_natCast]; exact hlQ
  have hp0 : p ≠ ⊥ := fun h0 => by
    rw [h0, Ideal.mem_bot] at hlp
    exact hl.ne_zero (by exact_mod_cast hlp)
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx p q hp0] at he
  have hmap : p.map (algebraMap ℤ (𝓞 ↥(sqrtF (l : ℚ)))) ≤ q := Ideal.map_le_iff_le_comap.2 le_rfl
  refine (Ideal.ramificationIdx'_ne_one_iff hmap).2 ?_ he
  have hint : IsIntegral ℤ (⟨ArtinGalois.Data.sq (l : ℚ), sq_mem' _⟩ : ↥(sqrtF (l : ℚ))) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (l : ℤ), Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
    apply Subtype.ext
    simp [Polynomial.eval₂_sub, sq_spec']
  let s : 𝓞 ↥(sqrtF (l : ℚ)) := ⟨_, hint⟩
  have hs2 : s ^ 2 = (l : 𝓞 ↥(sqrtF (l : ℚ))) := by
    apply NumberField.RingOfIntegers.ext
    apply Subtype.ext
    show ArtinGalois.Data.sq (l : ℚ) ^ 2 = ((l : ℕ) : Qb)
    rw [sq_spec']
    simp
  have hsq : s ∈ q := by
    have h2 : (algebraMap (𝓞 ↥(sqrtF (l : ℚ))) Zb s) ^ 2 ∈ Q := by
      rw [← map_pow, hs2, map_natCast]; exact hlQ
    exact hQ.isPrime.mem_of_pow_mem 2 h2
  have hl2 : (l : 𝓞 ↥(sqrtF (l : ℚ))) ∈ q ^ 2 := by
    rw [← hs2, pow_two, pow_two]; exact Ideal.mul_mem_mul hsq hsq
  rw [Ideal.map_le_iff_le_comap]
  intro n hn
  have hdvd : (l : ℤ) ∣ n := by
    by_contra hnd
    have hcop : IsCoprime (l : ℤ) n := (Int.isCoprime_iff_gcd_eq_one).2 (by
      have := Int.gcd_dvd_left (a := (l : ℤ)) (b := n)
      rcases (Nat.dvd_prime hl).1 (by exact_mod_cast this) with h1 | h1
      · exact h1
      · exfalso; apply hnd
        have := Int.gcd_dvd_right (a := (l : ℤ)) (b := n)
        rw [h1] at this; exact_mod_cast this)
    obtain ⟨u, v, huv⟩ := hcop
    have h1 : (1 : ℤ) ∈ p := huv ▸ add_mem (Ideal.mul_mem_left _ u hlp) (Ideal.mul_mem_left _ v hn)
    exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨m, rfl⟩ := hdvd
  show algebraMap ℤ _ ((l : ℤ) * m) ∈ q ^ 2
  rw [map_mul, map_natCast]
  exact Ideal.mul_mem_right _ _ hl2

theorem exists_l3 (L1 : Fld) [FiniteDimensional ℚ L1] (hst : ∀ g : AbsGaloisRat, ∀ x ∈ L1, g x ∈ L1) :
    ∃ l3 : ℕ, l3.Prime ∧ UnrIn L1 l3 ∧ ArtinGalois.Data.sq (l3 : ℚ) ∉ L1 := by
  obtain ⟨n, hn0, hn⟩ := CharactersWithLocalConditions.ram_finite L1
  obtain ⟨l, hln, hl⟩ := Nat.exists_infinite_primes (n + 1)
  have hnot : ∀ P : Ideal Zb, (l : Zb) ∈ P → P ≠ ⊤ → (n : Zb) ∉ P := by
    intro P hlP hPt hnP
    have hcop : Nat.Coprime l n := (Nat.Prime.coprime_iff_not_dvd hl).2
      (fun hd => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd; omega)
    obtain ⟨u, v, huv⟩ := (Nat.isCoprime_iff_coprime.2 hcop).map (Int.castRingHom Zb)
    have h1 : (1 : Zb) ∈ P := by
      rw [← huv]
      refine add_mem (Ideal.mul_mem_left _ u ?_) (Ideal.mul_mem_left _ v ?_)
      · simpa using hlP
      · simpa using hnP
    exact hPt ((Ideal.eq_top_iff_one _).2 h1)
  refine ⟨l, hl, ?_, ?_⟩
  · intro P hP hlP g hg σ x hx
    exact (CharactersWithLocalConditions.mem_Gal.1 (hn P (hnot P hlP hP.ne_top) hg)) _ (hst σ x hx)
  · intro hs
    have hmax : (Ideal.span {(l : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hl).irreducible
    obtain ⟨Q, hQ, hlo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := Zb) (Ideal.span {(l : ℤ)})
    have hlQ : (l : Zb) ∈ Q := by
      have : (l : ℤ) ∈ Q.under ℤ := by rw [← hlo.over]; exact Ideal.mem_span_singleton_self _
      simpa using this
    apply ramified l hl Q hlQ
    rintro g ⟨hg, -⟩ x
    have hle : sqrtF (l : ℚ) ≤ L1 := IntermediateField.adjoin_simple_le_iff.2 hs
    exact (CharactersWithLocalConditions.mem_Gal.1 (hn Q (hnot Q hlQ hQ.ne_top) hg)) _ (hle x.2)

end ArtinGaloisProofs.SolvableLayerTower
