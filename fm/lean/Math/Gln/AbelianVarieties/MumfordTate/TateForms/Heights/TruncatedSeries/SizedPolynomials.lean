import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.MonomialDivision

open MvPolynomial NumberField
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG

lemma sized_of_natDegree_le_of_abs_coeff_le {K P : Type} [Field K] [Fintype P] (θ : K) (F : Polynomial ℤ) (Cd h t : ℕ)
    (hFd : F.natDegree ≤ Cd) (hFc : ∀ i, |F.coeff i| ≤ 2 ^ h) (ht : Cd + h ≤ t) :
    Szd (P := P) θ t (C (Polynomial.aeval θ F)) := by
  have := sized_sum_of_degree_le_of_card_mul_le (P := P) θ {0} 1 (fun _ => F) id h Cd 0 t (fun _ _ => ⟨hFd, hFc⟩)
    (fun β hβ => by rw [Finset.mem_singleton] at hβ; subst hβ; simp) (by omega)
    (by
      have h1 := nat_succ_le_two_pow Cd
      have h2 : 2 ^ Cd * 2 ^ h ≤ 2 ^ t := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) ht
      simp only [Finset.card_singleton, Int.natAbs_one, one_mul]
      exact (Nat.mul_le_mul_right _ h1).trans h2)
  convert this using 1
  simp only [Finset.sum_singleton, id_eq, Int.cast_one, one_mul, ← C_apply, C_1, mul_one]

lemma sized_natCast_const {K P : Type} [Field K] [Fintype P] (θ : K) (n h t : ℕ) (hn : n ≤ 2 ^ h) (ht : h ≤ t) :
    Szd (P := P) θ t (C (n : K)) := by
  have := sized_of_natDegree_le_of_abs_coeff_le (P := P) θ (Polynomial.C (n : ℤ)) 0 h t (by rw [Polynomial.natDegree_C])
    (fun i => by
      rw [Polynomial.coeff_C]
      split_ifs
      · rw [abs_of_nonneg (by positivity)]; exact_mod_cast hn
      · simp) (by omega)
  simpa using this

lemma sized_X_pow {K P : Type} [Field K] [Fintype P] (θ : K) (i : P) (k t : ℕ) (hk : k ≤ t) :
    Szd (P := P) θ t (X i ^ k) := by
  have := sized_sum_of_degree_le_of_card_mul_le (P := P) θ {Finsupp.single i k} 1 (fun _ => 1) id 0 0 k t
    (fun _ _ => ⟨by simp, fun j => by rw [Polynomial.coeff_one]; split_ifs <;> simp⟩)
    (fun β hβ => by rw [Finset.mem_singleton] at hβ; subst hβ; simp) (by omega)
    (by simpa using Nat.one_le_two_pow)
  convert this using 1
  simp only [Finset.sum_singleton, id_eq, map_one, Int.cast_one, mul_one, C_1, one_mul, X_pow_eq_monomial]

lemma smul_sum_monomial_eq_sum_C_mul_monomial {K P : Type} [Field K] [NumberField K] (bx : Finset (P →₀ ℕ)) (y : (P →₀ ℕ) → 𝓞 K)
    (Fy : (P →₀ ℕ) → Polynomial ℤ) (θ : 𝓞 K) (e p L s d : ℕ) (hp : (p : K) ≠ 0)
    (hF : ∀ β, (e : 𝓞 K) * y β = Polynomial.aeval θ (Fy β)) :
    (((e ^ (2 * d + 1) * p ^ (L * (s + 1)) : ℕ) : 𝓞 K) : K) •
      (C (((p ^ L : ℕ) : K)⁻¹) * map (algebraMap (𝓞 K) K) (∑ β ∈ bx, monomial β (y β))) =
    ∑ β ∈ bx, C ((((e ^ (2 * d) * p ^ (L * s) : ℕ) : ℤ) : K) * Polynomial.aeval (θ : K) (Fy β)) *
      monomial (id β) 1 := by
  rw [smul_eq_C_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_monomial, C_mul_monomial, C_mul_monomial, C_mul_monomial, id, mul_one]
  congr 1
  have hc := congrArg (fun z : 𝓞 K => (z : K)) (hF β)
  push_cast at hc
  rw [ringOfIntegers_coe_aeval] at hc
  rw [← hc]
  push_cast
  field_simp
  ring

end MumfordTateTateForms.LU.S
