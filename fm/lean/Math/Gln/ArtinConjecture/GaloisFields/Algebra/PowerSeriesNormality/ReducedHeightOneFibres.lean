import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.StepAtOnePrime
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.HeightOneValuativeCriterion

section
variable {T : Type} [CommRing T] [IsDomain T] [IsNoetherianRing T] [IsIntegrallyClosed T]

theorem param (P : Ideal T) [P.IsPrime] (hP : P.height = 1) {δ : T} (hδ : δ ≠ 0) :
    ∃ π : T, π ≠ 0 ∧ π ∈ P ∧ (∀ p ∈ P, ∃ s ∉ P, π ∣ s * p) ∧
      ∃ (n : ℕ) (s1 s2 : T), s1 ∉ P ∧ s2 ∉ P ∧ s1 * δ = s2 * π ^ n := by
  let L := Localization.AtPrime P
  have := ArtinSoluble.CA.isDiscreteValuationRing_of_height_one P hP
  have hinj : Function.Injective (algebraMap T L) := IsLocalization.injective L P.primeCompl_le_nonZeroDivisors
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible L
  obtain ⟨⟨π, s0⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl ϖ
  have hirr : Irreducible (algebraMap T L π) :=
    Associated.irreducible ⟨(IsLocalization.map_units L s0).unit, IsLocalization.mk'_spec L π s0⟩ hϖ
  have hπP : π ∈ P := by
    by_contra h
    exact hirr.not_isUnit ((IsLocalization.AtPrime.isUnit_to_map_iff L P π).2 h)
  have hπ0 : π ≠ 0 := fun h => hirr.ne_zero (by rw [h, map_zero])
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 hirr
  refine ⟨π, hπ0, hπP, fun p hp => ?_, ?_⟩
  · have hm : algebraMap T L p ∈ IsLocalRing.maximalIdeal L :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff L P p).2 hp
    rw [hmax, Ideal.mem_span_singleton'] at hm
    obtain ⟨c, hc⟩ := hm
    obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl c
    have : algebraMap T L (t * p) = algebraMap T L (b * π) := by
      rw [map_mul, ← hc, map_mul, ← mul_assoc, mul_comm (algebraMap T L (t : T)), IsLocalization.mk'_spec]
    obtain ⟨c0, hc0⟩ := (IsLocalization.eq_iff_exists P.primeCompl L).1 this
    exact ⟨c0 * t, not_mem_mul c0.2 t.2, c0 * b, by linear_combination hc0⟩
  · have hδL : algebraMap T L δ ≠ 0 := fun h => hδ (hinj (by rw [h, map_zero]))
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hδL hirr
    obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.mk'_surjective P.primeCompl (u : L)
    have hat' : IsLocalization.mk' L a t = u := hat
    have ha : a ∉ P := (IsLocalization.AtPrime.isUnit_mk'_iff L P a t).1 (by rw [hat']; exact u.isUnit)
    have : algebraMap T L (t * δ) = algebraMap T L (a * π ^ n) := by
      rw [map_mul, hu, ← hat', map_mul, map_pow, ← mul_assoc, mul_comm (algebraMap T L (t : T)), IsLocalization.mk'_spec]
    obtain ⟨c0, hc0⟩ := (IsLocalization.eq_iff_exists P.primeCompl L).1 this
    exact ⟨n, c0 * t, c0 * a, not_mem_mul c0.2 t.2, not_mem_mul c0.2 ha, by linear_combination hc0⟩

variable {B : Type} [CommRing B] [Algebra T B]

theorem glue [Module.Flat T B] {δ : T} (hδ : δ ≠ 0) (x : B)
    (h : ∀ P : Ideal T, P.IsPrime → P.height = 1 → δ ∈ P → ∃ s ∉ P, algebraMap T B δ ∣ algebraMap T B s * x) :
    algebraMap T B δ ∣ x := by
  let I : Ideal T := Ideal.comap (algebraMap T B) ((Ideal.span {algebraMap T B δ}).colon (Ideal.span {x}))
  have hI : ∀ t, t ∈ I ↔ algebraMap T B δ ∣ algebraMap T B t * x := fun t => by
    simp [I, Submodule.mem_colon_singleton, Ideal.mem_span_singleton, smul_eq_mul]
  obtain ⟨t, htI, ht⟩ : ∃ t ∈ I, ∀ a : T, δ ∣ t * a → δ ∣ a := by
    by_contra! H
    have hsub : (I : Set T) ⊆ ⋃ p ∈ associatedPrimes T (T ⧸ Ideal.span {δ}), (p : Set T) := by
      intro t ht
      rw [biUnion_associatedPrimes_eq_zero_divisors]
      obtain ⟨a, h1, h2⟩ := H t ht
      refine ⟨Ideal.Quotient.mk _ a, ?_, ?_⟩
      · rwa [Ne, Ideal.Quotient.eq_zero_iff_dvd]
      · rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_dvd]
        exact h1
    have hfin := associatedPrimes.finite T (T ⧸ Ideal.span {δ})
    have hsub' : (I : Set T) ⊆ ⋃ i ∈ (↑hfin.toFinset : Set (Ideal T)), (id i : Set T) := by
      simpa using hsub
    obtain ⟨P, hP, hIP⟩ := (Ideal.subset_union_prime ⊥ ⊥
      (fun i hi _ _ => (AssociatedPrimes.mem_iff.1 (hfin.mem_toFinset.1 hi)).isPrime)).1 hsub'
    have hP' := AssociatedPrimes.mem_iff.1 (hfin.mem_toFinset.1 hP)
    have := hP'.isPrime
    obtain ⟨s, hs, hsI⟩ := h P hP'.isPrime (ArtinSoluble.CA.height_of_isAssociatedPrime hδ hP')
      (hIP ((hI δ).2 (dvd_mul_right _ _)))
    exact hs (hIP ((hI s).2 hsI))
  obtain ⟨v, hv⟩ := (hI t).1 htI
  exact dvd_of_flat ht hv.symm

theorem core [Module.Flat T B]
    (hred : ∀ P : Ideal T, P.IsPrime → P.height = 1 → ∀ (y : B) (s : T) (m : ℕ), s ∉ P →
      algebraMap T B s * y ^ (m + 1) ∈ P.map (algebraMap T B) → y ∈ P.map (algebraMap T B))
    {δ : T} (hδ : δ ≠ 0) (x : B) (hx : ∀ j : ℕ, algebraMap T B δ ^ j ∣ x ^ (j + 1)) :
    algebraMap T B δ ∣ x := by
  refine glue hδ x fun P hP h1 _ => ?_
  obtain ⟨π, hπ0, hπP, hPπ, n, s1, s2, hs1, hs2, he⟩ := param P h1 hδ
  exact local_step P hπ0 hπP hPπ hs1 hs2 he (hred P hP h1) x hx

end

end ArtinGaloisProofs.HeightOneValuativeCriterion
