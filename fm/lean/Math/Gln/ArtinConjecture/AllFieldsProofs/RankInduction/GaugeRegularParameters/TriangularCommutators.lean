import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.BlockSpace
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.GoodMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.RegularParameterCommutators
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ IsLocalRing

theorem regAt_sup {R : Type} [CommRing R] {J 𝔩 : Ideal R} {ι : Type} [Fintype ι] (x : ι → R) (h : RegAt J 𝔩)
    (mem : ∀ i, x i ∈ 𝔩) (ind : ∀ a : ι → R, ∑ i, a i * x i ∈ sat (J ⊔ 𝔩 ^ 2) 𝔩 → ∀ i, a i ∈ 𝔩) :
    RegAt (J ⊔ Ideal.span (Set.range x)) 𝔩 := by
  obtain ⟨q, hreg⟩ := h
  refine ⟨q, ?_⟩
  rw [Ideal.map_sup, Ideal.map_span, ← Set.range_comp]
  haveI := hreg
  refine Ex.Indep.regular (ι := ι) (x := algebraMap R (Localization.AtPrime 𝔩) ∘ x) ⟨fun i => ?_, fun a ha i => ?_⟩
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔩) 𝔩 (x i)).2 (mem i)
  · obtain ⟨u, hu⟩ := IsLocalization.exist_integer_multiples_of_finite 𝔩.primeCompl a
    choose s hs using hu
    have key : algebraMap R (Localization.AtPrime 𝔩) (∑ i, s i * x i) ∈ (J ⊔ 𝔩 ^ 2).map (algebraMap R (Localization.AtPrime 𝔩)) := by
      rw [Ideal.map_sup, Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal 𝔩 (Localization.AtPrime 𝔩)]
      convert Ideal.mul_mem_left _ (algebraMap R (Localization.AtPrime 𝔩) (u : R)) ha using 1
      simp [Finset.mul_sum, hs, Algebra.smul_def, mul_assoc]
    obtain ⟨t, ht, ht'⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔩.primeCompl (Localization.AtPrime 𝔩) _ _).1 key
    have := (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔩) 𝔩 _).2
      (ind s (Ideal.subset_span ⟨t, ht, ht'⟩) i)
    rw [hs i, Algebra.smul_def] at this
    exact ((maximalIdeal.isMaximal (Localization.AtPrime 𝔩)).isPrime.mem_or_mem this).resolve_left
      fun m => u.2 ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔩) 𝔩 _).1 m)

theorem tri_indep {K : Type} [CommRing K] [IsDomain K] {m : Type} [Fintype m] [DecidableEq m] (r : m → ℤ) (inj : Function.Injective r)
    (C a : Matrix m m K) (hC : ∀ i k, r k < r i → C i k = 0) (hd : ∀ i k, r k < r i → C i i ≠ C k k)
    (ha : ∀ i k, ¬ r k < r i → a i k = 0)
    (h : ∀ i₀ k₀, r k₀ < r i₀ → ∑ k, a i₀ k * C k₀ k - ∑ i, a i k₀ * C i i₀ = 0) : a = 0 := by
  suffices H : ∀ (n : ℕ) (i k : m), r k < r i → (r i - r k).toNat = n → a i k = 0 by
    ext i k
    by_cases l : r k < r i
    · exact H _ i k l rfl
    · exact ha i k l
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i₀ k₀ l e
    have small {i k : m} (lt : r i - r k < r i₀ - r k₀) : a i k = 0 := by
      by_cases l' : r k < r i
      · exact ih _ (by omega) i k l' rfl
      · exact ha i k l'
    have := h i₀ k₀ l
    rw [Finset.sum_eq_single k₀, Finset.sum_eq_single i₀] at this
    · rw [← mul_sub] at this
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (hd i₀ k₀ l).symm)
    · intro i _ ne
      have := inj.ne ne
      by_cases l' : r i₀ < r i
      · rw [hC i i₀ l', mul_zero]
      · rw [small (by omega), zero_mul]
    · simp
    · intro k _ ne
      have := inj.ne ne
      by_cases l' : r k < r k₀
      · rw [hC k₀ k l', mul_zero]
      · rw [small (by omega), zero_mul]
    · simp

theorem eq_one_of_pow {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {x : ℤ_[p]} (hx : (p : ℤ_[p]) ∣ x - 1) {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n = 1) : x = 1 := by
  have pp : Prime (p : ℤ_[p]) := PadicInt.prime_p
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases dn : p ∣ n
    · obtain ⟨m, rfl⟩ := dn
      have m0 : m ≠ 0 := right_ne_zero_of_mul hn
      have lt : m < p * m := lt_mul_left (Nat.pos_of_ne_zero m0) (Fact.out : p.Prime).one_lt
      have hxp : x ^ p = 1 := ih m lt (hx.trans (sub_one_dvd_pow_sub_one x p)) m0 (by rw [← pow_mul]; exact h)
      by_contra ne
      obtain ⟨b, hb⟩ := hx
      have xe : x = 1 + (p : ℤ_[p]) * b := by rw [← hb]; ring
      have z : (∑ i ∈ Finset.range p, x ^ i) * (x - 1) = 0 := by rw [geom_sum_mul, hxp, sub_self]
      have z' := (mul_eq_zero.1 z).resolve_right (sub_ne_zero.2 ne)
      have d := odd_sq_dvd_geom_sum₂_sub (R := ℤ_[p]) (a := 1) (b := b) ((Fact.out : p.Prime).odd_of_ne_two hp)
      simp only [one_pow, mul_one, ← xe, z', zero_sub, dvd_neg, sq] at d
      exact pp.not_unit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left pp.ne_zero).1 (by simpa using d)))
    · by_contra ne
      have z : (∑ i ∈ Finset.range n, x ^ i) * (x - 1) = 0 := by rw [geom_sum_mul, h, sub_self]
      have z' := (mul_eq_zero.1 z).resolve_right (sub_ne_zero.2 ne)
      have d : (p : ℤ_[p]) ∣ (n : ℤ_[p]) := by
        have : (p : ℤ_[p]) ∣ ∑ i ∈ Finset.range n, (x ^ i - 1) :=
          Finset.dvd_sum fun i _ => hx.trans (sub_one_dvd_pow_sub_one x i)
        simpa [Finset.sum_sub_distrib, z'] using this
      exact dn (by
        have := (PadicInt.norm_lt_one_iff_dvd (n : ℤ_[p])).2 d
        exact_mod_cast (PadicInt.norm_int_lt_one_iff_dvd (k := (n : ℤ))).1 (by exact_mod_cast this))

end ArtinAllFieldsProofs.RegularParameterCommutators
