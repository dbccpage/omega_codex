import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.KisinCrystallineRing.FiniteImage
set_option autoImplicit false
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.DeterminantAtArithmeticPoints
open DworkFamily.St (Ql)

variable {p : ℕ} [Fact p.Prime]

theorem norm_root_le {Q : (Ql p)[X]} (hQ : Q.Monic) (hc : ∀ i, ‖Q.coeff i‖ ≤ 1) {z : Ql p}
    (hz : Q.eval z = 0) : ‖z‖ ≤ 1 := by
  by_contra h
  push Not at h
  have hsum := Polynomial.eval_eq_sum_range (p := Q) z
  rw [hz, Finset.sum_range_succ, hQ.coeff_natDegree, one_mul] at hsum
  set n := Q.natDegree with hn
  have hn0 : 0 < n := by
    by_contra h0
    have h00 : n = 0 := by omega
    rw [h00] at hsum
    simp at hsum
  have hS : ‖∑ i ∈ Finset.range n, Q.coeff i * z ^ i‖ ≤ ‖z‖ ^ (n - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [norm_mul, norm_pow]
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.1 hi; omega
    calc ‖Q.coeff i‖ * ‖z‖ ^ i ≤ 1 * ‖z‖ ^ i := mul_le_mul_of_nonneg_right (hc i) (by positivity)
      _ ≤ ‖z‖ ^ (n - 1) := by rw [one_mul]; exact pow_le_pow_right₀ h.le hi'
  have e : z ^ n = -(∑ i ∈ Finset.range n, Q.coeff i * z ^ i) := by linear_combination -hsum
  have h1 : ‖z‖ ^ n ≤ ‖z‖ ^ (n - 1) := by rw [← norm_pow, e, norm_neg]; exact hS
  have h2 : ‖z‖ ^ (n - 1) < ‖z‖ ^ n := pow_lt_pow_right₀ h (by omega)
  linarith

theorem norm_le_of_integral {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (hint : f.IsIntegral)
    (y : T →+* Ql p) (hb : ∀ s, ‖y (f s)‖ ≤ 1) (t : T) : ‖y t‖ ≤ 1 := by
  obtain ⟨Q, hm, hQ⟩ := hint t
  refine norm_root_le (Q := Q.map (y.comp f)) (hm.map (y.comp f)) (fun i => ?_) ?_
  · rw [coeff_map]; exact hb _
  · rw [eval_map, ← Polynomial.hom_eval₂, hQ, map_zero]

theorem norm_algebraMap_padicInt₇ (q : ℤ_[p]) : ‖algebraMap ℤ_[p] (Ql p) q‖ = ‖q‖ := by
  rw [show algebraMap ℤ_[p] (Ql p) q = algebraMap ℚ_[p] (Ql p) (q : ℚ_[p]) from rfl, norm_algebraMap']
  rfl

theorem norm_algebraMap_le_of_toZMod_eq_zero {q : ℤ_[p]} (h : PadicInt.toZMod q = 0) :
    ‖algebraMap ℤ_[p] (Ql p) q‖ ≤ (p : ℝ)⁻¹ := by
  rw [norm_algebraMap_padicInt₇]
  have hm : q ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [← PadicInt.ker_toZMod]; exact h
  have hlt : ‖q‖ < 1 := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff] at hm
    exact lt_of_le_of_ne (PadicInt.norm_le_one q) hm
  obtain ⟨r, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd q).1 hlt
  rw [norm_mul, PadicInt.norm_p]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one r)

theorem pow_sub_one_small {z : Ql p} (hz : ‖z‖ = 1) : ∃ m : ℕ, 0 < m ∧ ‖z ^ m - 1‖ < 1 := by
  obtain ⟨Q, hm, hQ⟩ := ArtinGaloisProofs.KisinCrystallineQuotient.isIntegral_padicInt_of_norm_le_one (p := p) hz.le
  have hQ' : aeval z Q = 0 := by rw [aeval_def]; exact hQ
  have hQ1 : Q ≠ 1 := by
    rintro rfl
    rw [map_one] at hQ'
    exact one_ne_zero hQ'
  set n := Q.natDegree with hn
  let F : ℕ → (Fin n → ZMod p) := fun k i => PadicInt.toZMod ((X ^ k %ₘ Q).coeff i)
  have key : ∀ a b, a < b → F a = F b → ‖z ^ (b - a) - 1‖ < 1 := by
    intro a b hab hF
    set d := X ^ b %ₘ Q - X ^ a %ₘ Q with hd
    have hdeg : d.natDegree < n := by
      refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · exact natDegree_modByMonic_lt _ hm hQ1
      · exact natDegree_modByMonic_lt _ hm hQ1
    have hval : aeval z d = z ^ b - z ^ a := by
      rw [hd, map_sub, aeval_modByMonic_eq_self_of_root hQ', aeval_modByMonic_eq_self_of_root hQ']
      simp
    rw [aeval_eq_sum_range' hdeg] at hval
    have hsm : ‖z ^ b - z ^ a‖ ≤ (p : ℝ)⁻¹ := by
      rw [← hval]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
      have hi' : i < n := Finset.mem_range.1 hi
      have h0 : PadicInt.toZMod (d.coeff i) = 0 := by
        have := congrFun hF ⟨i, hi'⟩
        simp only [F] at this
        rw [hd, coeff_sub, map_sub, this, sub_self]
      rw [Algebra.smul_def, norm_mul, norm_pow, hz, one_pow, mul_one]
      exact norm_algebraMap_le_of_toZMod_eq_zero h0
    have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    have e : z ^ b - z ^ a = z ^ a * (z ^ (b - a) - 1) := by
      rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hab.le, mul_one]
    rw [e, norm_mul, norm_pow, hz, one_pow, one_mul] at hsm
    exact hsm.trans_lt hp1
  obtain ⟨a, b, hab, hF⟩ : ∃ a b, a ≠ b ∧ F a = F b := by
    by_contra h
    push Not at h
    exact not_injective_infinite_finite F fun a b e => by
      by_contra h'
      exact h a b h' e
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨b - a, by omega, key a b h hF⟩
  · exact ⟨a - b, by omega, key b a h hF.symm⟩

theorem small_of_units {R : Type} [CommRing R] (y : R →+* Ql p) (hb : ∀ t, ‖y t‖ ≤ 1) (t : R)
    (hu : ∀ m : ℕ, 0 < m → IsUnit (t ^ m - 1)) : ‖y t‖ < 1 := by
  refine lt_of_le_of_ne (hb t) fun h1 => ?_
  obtain ⟨m, hm, hlt⟩ := pow_sub_one_small h1
  obtain ⟨u, hu'⟩ := hu m hm
  have e : y (t ^ m - 1) * y (↑u⁻¹) = 1 := by rw [← hu', ← map_mul, Units.mul_inv, map_one]
  have hge : (1 : ℝ) ≤ ‖y (t ^ m - 1)‖ := by
    have h2 := congrArg norm e
    rw [norm_mul, norm_one] at h2
    nlinarith [hb (↑u⁻¹ : R), norm_nonneg (y (t ^ m - 1)), norm_nonneg (y (↑u⁻¹ : R))]
  rw [map_sub, map_pow, map_one] at hge
  linarith

theorem small_of_nonunit {R : Type} [CommRing R] [IsLocalRing R] (y : R →+* Ql p) (hb : ∀ t, ‖y t‖ ≤ 1)
    (t : R) (ht : ¬ IsUnit t) : ‖y t‖ < 1 :=
  small_of_units y hb t fun m hm => by
    have h1 : t ∈ IsLocalRing.maximalIdeal R := ht
    have h2 : t ^ m ∈ nonunits R := Ideal.pow_mem_of_mem _ h1 m hm
    have h3 := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ h2
    rw [show t ^ m - 1 = -(1 - t ^ m) by ring]
    exact h3.neg

theorem eq_of_sq {a b o : Ql p} (h2 : ‖(2 : Ql p)‖ = 1) (ho : ‖o‖ = 1) (hab : a ^ 2 = b ^ 2)
    (ha : ‖a - o‖ < 1) (hb : ‖b - o‖ < 1) : a = b := by
  have h0 : (a - b) * (a + b) = 0 := by linear_combination hab
  rcases mul_eq_zero.1 h0 with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have e : (2 : Ql p) * o = -((a - o) + (b - o)) := by linear_combination h
    have : ‖(2 : Ql p) * o‖ < 1 := by
      rw [e, norm_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
    rw [norm_mul, h2, ho, one_mul] at this
    exact lt_irrefl _ this

theorem two_norm (hp : p ≠ 2) : ‖(2 : Ql p)‖ = 1 := by
  have e : (2 : Ql p) = algebraMap ℤ_[p] (Ql p) ((2 : ℕ) : ℤ_[p]) := by
    rw [map_natCast]; norm_num
  rw [e, norm_algebraMap_padicInt₇, PadicInt.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).2 hp

end ArtinGaloisProofs.DeterminantAtArithmeticPoints
