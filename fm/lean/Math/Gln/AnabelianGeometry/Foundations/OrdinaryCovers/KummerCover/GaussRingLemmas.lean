import Mathlib

noncomputable section

namespace PadicSections
namespace Z

open Polynomial

theorem valuation_algebraMap_eq_one₅ {F F' : Type*} [Field F] [Field F'] [Algebra F F'] (A : ValuationSubring F)
    (B : ValuationSubring F') (hB : ∀ a : F, algebraMap F F' a ∈ B ↔ a ∈ A) (f : F) (hf : f ∈ A)
    (hv : A.valuation f = 1) : B.valuation (algebraMap F F' f) = 1 := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hv
  have hi : f⁻¹ ∈ A := by
    rw [← A.valuation_le_one_iff, map_inv₀, hv, inv_one]
  have h1 := (B.valuation_le_one_iff _).2 ((hB f).2 hf)
  have h2 := (B.valuation_le_one_iff _).2 ((hB _).2 hi)
  have h3 : B.valuation (algebraMap F F' f) * B.valuation (algebraMap F F' f⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hf0, map_one, map_one]
  refine le_antisymm h1 ?_
  by_contra h
  push_neg at h
  have := mul_lt_one_of_lt_of_le h h2
  rw [h3] at this
  exact lt_irrefl _ this

theorem valuation_kummerRoot_eq_one {F F' : Type*} [Field F] [Field F'] [Algebra F F'] (A : ValuationSubring F)
    (B : ValuationSubring F') (hB : ∀ a : F, algebraMap F F' a ∈ B ↔ a ∈ A) (N : ℕ) (hN : 0 < N)
    (y : F') (f : F) (hy : y ^ N = algebraMap F F' f) (hf : f ∈ A) (hv : A.valuation f = 1) :
    B.valuation y = 1 := by
  have h := valuation_algebraMap_eq_one₅ A B hB f hf hv
  rw [← hy, map_pow] at h
  rcases lt_trichotomy (B.valuation y) 1 with h1 | h1 | h1
  · have := pow_lt_one₀ (zero_le' ) h1 hN.ne'
    rw [h] at this; exact absurd this (lt_irrefl _)
  · exact h1
  · have := one_lt_pow₀ h1 hN.ne'
    rw [h] at this; exact absurd this (lt_irrefl _)

theorem eval_kummerRoot_ne_zero_of_natDegree_lt {Fb K : Type*} [Field Fb] [Field K] (ι : Fb →+* K) (N : ℕ) (hN : 0 < N)
    (fb : Fb) (hirr : Irreducible (X ^ N - C fb)) (z : K) (hz : z ^ N = ι fb) (q : Fb[X])
    (hq : q ≠ 0) (hqN : q.natDegree < N) : q.eval₂ ι z ≠ 0 := by
  letI : Algebra Fb K := ι.toAlgebra
  intro h0
  have hm : (X ^ N - C fb).Monic := monic_X_pow_sub_C fb hN.ne'
  have ha : aeval z (X ^ N - C fb) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [hz]; exact sub_self _
  have he := minpoly.eq_of_irreducible_of_monic hirr ha hm
  have hd : minpoly Fb z ∣ q := minpoly.dvd Fb z h0
  rw [← he] at hd
  have := natDegree_le_of_dvd hd hq
  rw [natDegree_X_pow_sub_C] at this
  omega

theorem valuation_sum_mul_pow_eq_one {F F' Fb : Type*} [Field F] [Field F'] [Field Fb] [Algebra F F']
    (A : ValuationSubring F) (res : A →+* Fb) (B : ValuationSubring F')
    (hB : ∀ a : F, algebraMap F F' a ∈ B ↔ a ∈ A) (ι : Fb →+* IsLocalRing.ResidueField B)
    (hι : ∀ (a : F) (ha : a ∈ A) (ha' : algebraMap F F' a ∈ B),
      ι (res ⟨a, ha⟩) = IsLocalRing.residue B ⟨algebraMap F F' a, ha'⟩)
    (N : ℕ) (hN : 0 < N) (y : F') (f : F) (hy : y ^ N = algebraMap F F' f) (hf : f ∈ A)
    (hv : A.valuation f = 1) (hirr : Irreducible (X ^ N - C (res ⟨f, hf⟩)))
    (b : ℕ → A) (s : ℕ) (hs : s < N) (hbs : res (b s) ≠ 0) :
    B.valuation (∑ t ∈ Finset.range N, algebraMap F F' (b t) * y ^ t) = 1 := by
  have hyB : y ∈ B := (B.valuation_le_one_iff _).1 (valuation_kummerRoot_eq_one A B hB N hN y f hy hf hv).le
  have hbB : ∀ t, algebraMap F F' (b t) ∈ B := fun t => (hB _).2 (b t).2
  set w : B := ∑ t ∈ Finset.range N, ⟨algebraMap F F' (b t), hbB t⟩ * ⟨y, hyB⟩ ^ t with hw
  have hwc : (w : F') = ∑ t ∈ Finset.range N, algebraMap F F' (b t) * y ^ t := by
    rw [hw]; push_cast; rfl
  rw [← hwc, ← B.valuation_eq_one_iff]
  set yb := IsLocalRing.residue B ⟨y, hyB⟩
  set qb : Fb[X] := ∑ t ∈ Finset.range N, C (res (b t)) * X ^ t with hqb
  have hres : IsLocalRing.residue B w = qb.eval₂ ι yb := by
    rw [hqb, eval₂_finset_sum, hw, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_pow]
    congr 1
    exact (hι _ (b t).2 (hbB t)).symm
  have hcoeff : qb.coeff s = res (b s) := by
    rw [hqb, finset_sum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range.2 hs]
  have hq0 : qb ≠ 0 := by
    intro h; rw [h, coeff_zero] at hcoeff; exact hbs hcoeff.symm
  have hqN : qb.natDegree < N := by
    have : qb.natDegree ≤ N - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [hqb, finset_sum_coeff]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [coeff_C_mul_X_pow, if_neg]
      have := Finset.mem_range.1 ht
      omega
    omega
  have hfB : algebraMap F F' f ∈ B := (hB f).2 hf
  have hz : yb ^ N = ι (res ⟨f, hf⟩) := by
    rw [hι f hf hfB, ← map_pow]
    congr 1
    exact Subtype.ext (by simp [hy])
  have hne := eval_kummerRoot_ne_zero_of_natDegree_lt ι N hN _ hirr yb hz qb hq0 hqN
  rw [← hres] at hne
  by_contra hnu
  exact hne ((IsLocalRing.residue_eq_zero_iff w).2 hnu)

end Z
end PadicSections
