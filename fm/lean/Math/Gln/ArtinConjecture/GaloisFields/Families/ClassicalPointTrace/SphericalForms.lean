import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.ScalarAtLevel
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F8t_cl
open ArtinGalois.Fam ArtinGalois.Fam.F8t_cl
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
set_option genInjectivity false
set_option genSizeOf false
set_option maxHeartbeats 800000

section places
variable {K : Type} [Field K] [NumberField K]
theorem not_unit_nat {ℓ : ℕ} (hℓ : ℓ.Prime) : ¬ IsUnit (ℓ : 𝓞 K) := by
  intro h
  have h2 := h.map (Algebra.norm ℤ (S := 𝓞 K))
  rw [show (ℓ : 𝓞 K) = algebraMap ℤ (𝓞 K) ℓ from (map_natCast _ _).symm, Algebra.norm_algebraMap,
    RingOfIntegers.rank] at h2
  have h3 := Int.isUnit_iff_natAbs_eq.1 h2
  rw [Int.natAbs_pow, Int.natAbs_natCast, Nat.pow_eq_one] at h3
  rcases h3 with h3 | h3
  · exact hℓ.one_lt.ne' h3
  · exact (Module.finrank_pos (R := ℚ) (M := K)).ne' h3
theorem exists_place_over {ℓ : ℕ} (hℓ : ℓ.Prime) : ∃ u : RamanujanSelberg.Pl K, (ℓ : 𝓞 K) ∈ u.asIdeal := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(ℓ : 𝓞 K)})
    (by rw [Ne, Ideal.span_singleton_eq_top]; exact not_unit_nat hℓ)
  refine ⟨⟨M, hM.isPrime, ?_⟩, hle (Ideal.subset_span rfl)⟩
  intro h0
  rw [h0, le_bot_iff, Ideal.span_singleton_eq_bot] at hle
  exact (show (ℓ : 𝓞 K) ≠ 0 by exact_mod_cast hℓ.ne_zero) hle
end places

variable {B : Base} {D : Datum B} {c : Coef B}

theorem exists_off (D : Datum B) (n : ℕ) : ∃ w : RamanujanSelberg.Pl D.K, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := by
  have hZ : ((↑D.S0 : Set (RamanujanSelberg.Pl D.F)) ∪ D.AuxiliaryPlaceSet₂ n).Finite := by
    refine D.S0.finite_toSet.union ?_
    unfold Datum.AuxiliaryPlaceSet₂
    split_ifs
    · exact Set.finite_empty
    · exact Set.finite_range _
  set N : ℕ := ∏ v ∈ hZ.toFinset, Ideal.absNorm v.asIdeal with hN
  have hN0 : ∀ v ∈ hZ.toFinset, 0 < Ideal.absNorm v.asIdeal := fun v _ =>
    Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  obtain ⟨ℓ, hℓN, hℓ⟩ := Nat.exists_infinite_primes (N + 1)
  obtain ⟨w, hw⟩ := exists_place_over (K := D.K) hℓ
  refine ⟨w, ?_⟩
  rintro ⟨v, hvZ, P, -, hPw, hPv⟩
  have hℓP : ((ℓ : ℕ) : Zb) ∈ P := by
    have : (ℓ : 𝓞 D.K) ∈ P.under (𝓞 D.K) := hPw ▸ hw
    rw [Ideal.under, Ideal.mem_comap, map_natCast] at this
    exact this
  have hℓv : (ℓ : 𝓞 D.F) ∈ v.asIdeal := by
    rw [← hPv, Ideal.under, Ideal.mem_comap, map_natCast]
    exact hℓP
  have hvmem : v ∈ hZ.toFinset := hZ.mem_toFinset.2 hvZ
  have hle : Ideal.absNorm v.asIdeal ≤ N := Nat.le_of_dvd (Finset.prod_pos hN0) (Finset.dvd_prod_of_mem _ hvmem)
  have hcop : Nat.Coprime ℓ (Ideal.absNorm v.asIdeal) := by
    rw [Nat.Prime.coprime_iff_not_dvd hℓ]
    intro hd
    have := Nat.le_of_dvd (hN0 v hvmem) hd
    omega
  have hc2 : IsCoprime (ℓ : 𝓞 D.F) (Ideal.absNorm v.asIdeal : 𝓞 D.F) := by
    have := (Nat.isCoprime_iff_coprime.2 hcop).map (Int.castRingHom (𝓞 D.F))
    simpa using this
  obtain ⟨a, b, hab⟩ := hc2
  have h1 : (1 : 𝓞 D.F) ∈ v.asIdeal := by
    rw [← hab]
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hℓv) (v.asIdeal.mul_mem_left _ (Ideal.absNorm_mem _))
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem sph_of_form {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : IsForm n χ φ) : ArtinGalois.Aut.Sph φ := by
  obtain ⟨w, hw⟩ := exists_off D n
  exact (h.2.2.2.1 w hw).1

end ArtinGaloisProofs.F8t_cl
