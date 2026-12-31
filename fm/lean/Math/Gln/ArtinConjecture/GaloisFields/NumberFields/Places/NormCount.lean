import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.GammaData
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PlaceNormCount
open DworkFamily.St

theorem two_le_absNorm {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    2 ≤ Ideal.absNorm v.asIdeal := by
  haveI := v.isMaximal
  obtain ⟨p, n, hn, -, hp, h⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  rw [h]
  exact hp.two_le.trans (Nat.le_self_pow hn.ne' p)

theorem card_le_finrank {F : Type} [Field F] [NumberField F] {p : ℕ} (hp : p.Prime)
    (s : Finset (HeightOneSpectrum (𝓞 F))) (hs : ∀ v ∈ s, (p : 𝓞 F) ∈ v.asIdeal) :
    s.card ≤ Module.finrank ℚ F := by
  have hdiv : ∏ I ∈ s.image HeightOneSpectrum.asIdeal, I ∣ Ideal.span {(p : 𝓞 F)} := by
    refine Finset.prod_primes_dvd _ ?_ ?_
    · intro I hI
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hI
      exact Ideal.prime_of_isPrime v.ne_bot v.isPrime
    · intro I hI
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hI
      exact Ideal.dvd_span_singleton.2 (hs v hv)
  have h1 := map_dvd Ideal.absNorm hdiv
  rw [map_prod, Finset.prod_image (fun a _ b _ h => HeightOneSpectrum.ext h),
    Ideal.absNorm_span_singleton, Algebra.norm_natCast, Int.natAbs_pow, Int.natAbs_natCast,
    RingOfIntegers.rank] at h1
  have h2 : p ^ s.card ∣ ∏ v ∈ s, Ideal.absNorm v.asIdeal := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun v hv => ?_
    haveI := v.isMaximal
    obtain ⟨q, n, hn, hq, hqp, h⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    have : q = p := by
      by_contra hne
      have hcop : Nat.Coprime q p := (Nat.coprime_primes hqp hp).2 hne
      obtain ⟨a, b, hab⟩ := Int.isCoprime_iff_nat_coprime.2 (by simpa using hcop :
        Nat.Coprime (q : ℤ).natAbs (p : ℤ).natAbs)
      apply v.isPrime.ne_top
      rw [Ideal.eq_top_iff_one]
      have he : ((a * q + b * p : ℤ) : 𝓞 F) = 1 := by rw [hab]; simp
      push_cast at he
      rw [← he]
      exact add_mem (Ideal.mul_mem_left _ _ hq) (Ideal.mul_mem_left _ _ (hs v hv))
    subst this
    rw [h]
    exact dvd_pow_self _ hn.ne'
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 (h2.trans h1)

theorem count {k : Fld} [NumberField k] [IsCMField k] (m : ℕ) (s : Finset (ArtinGalois.PW.places k).P)
    (hs : ∀ p ∈ s, ArtinGalois.AW.Places.nm p = m) : s.card ≤ 2 * Module.finrank ℚ k := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  obtain ⟨ℓ, n, hn, -, hℓ, h⟩ :=
    haveI := (ArtinGalois.AW.Places.pl p₀).1.isMaximal
    Ideal.exists_prime_and_absNorm_eq_pow (ArtinGalois.AW.Places.pl p₀).1.asIdeal
  have hm : m = ℓ ^ (n * ArtinGalois.AW.Places.deg p₀) := by
    rw [← hs _ hp₀, ArtinGalois.AW.Places.nm, pow_mul, ← h]; rfl
  have hmem : ∀ p ∈ s, (ℓ : 𝓞 k) ∈ (ArtinGalois.AW.Places.pl p).1.asIdeal := by
    intro p hp
    refine (ArtinGalois.AW.Places.pl p).1.isPrime.mem_of_pow_mem (n * ArtinGalois.AW.Places.deg p₀) ?_
    rw [← Nat.cast_pow, ← hm, ← hs p hp]
    show ((Ideal.absNorm _ ^ _ : ℕ) : 𝓞 k) ∈ _
    rw [Nat.cast_pow]
    exact Ideal.pow_mem_of_mem _ (Ideal.absNorm_mem _) _ p.1.2.2.pos
  let T : Finset (HeightOneSpectrum (𝓞 k)) := s.image fun p : (ArtinGalois.PW.places k).P => (ArtinGalois.AW.Places.pl p).1
  have hT : T.card ≤ Module.finrank ℚ k := card_le_finrank hℓ T (by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
    exact hmem p hp)
  have : s.card ≤ (T ×ˢ (Finset.univ : Finset Bool)).card := by
    refine Finset.card_le_card_of_injOn (fun p : (ArtinGalois.PW.places k).P => ((ArtinGalois.AW.Places.pl p).1, p.1.2.1)) ?_ ?_
    · intro p hp
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, and_true]
      exact Finset.mem_image_of_mem _ hp
    · intro p hp p' hp' he
      simp only [Prod.mk.injEq] at he
      obtain ⟨e1, e2⟩ := he
      have e1' : ArtinGalois.AW.Places.pl p = ArtinGalois.AW.Places.pl p' := Subtype.ext e1
      have e3 : ArtinGalois.AW.Places.deg p = ArtinGalois.AW.Places.deg p' := by
        have h3 := (hs p hp).trans (hs p' hp').symm
        unfold ArtinGalois.AW.Places.nm at h3
        rw [e1'] at h3
        exact Nat.pow_right_injective (two_le_absNorm (ArtinGalois.AW.Places.pl p').1) h3
      exact Subtype.ext (Prod.ext e1' (Prod.ext e2 (PNat.coe_injective e3)))
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at this
  omega

end ArtinGaloisProofs.PlaceNormCount

theorem ArtinGalois.PW.placeNormCount_holds : ArtinGalois.PW.PlAx := by
  intro k _ _
  refine ⟨fun v => ArtinGaloisProofs.PlaceNormCount.two_le_absNorm v.1, 2 * Module.finrank ℚ k, fun m => ?_⟩
  have hfin : {p : (ArtinGalois.PW.places k).P | ArtinGalois.AW.Places.nm p = m}.Finite := by
    by_contra h
    obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq h (2 * Module.finrank ℚ k + 1)
    have := ArtinGaloisProofs.PlaceNormCount.count m t fun p hp => ht hp
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact ArtinGaloisProofs.PlaceNormCount.count m _ fun p hp => hfin.mem_toFinset.1 hp
