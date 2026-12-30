import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace TrFib2A

open Polynomial

lemma sub_prod (K : Type) [Field K] [Fintype K] [DecidableEq K] (p f e : ℕ) [CharP K p] (hp : p.Prime)
    (hf : 1 ≤ f) (he : 1 ≤ e) (hK : Fintype.card K = (p ^ f) ^ e) :
    ∏ a ∈ (X ^ (p ^ f) - X : K[X]).roots.toFinset, (X - C a) = (X ^ (p ^ f) - X : K[X]) := by
  classical
  have hQ1 : 1 < p ^ f := Nat.one_lt_pow (by omega) hp.one_lt
  have hP0 : (X ^ (p ^ f) - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hQ1
  have hdvd : (X ^ (p ^ f) - X : K[X]) ∣ X ^ (p ^ f) ^ e - X := by
    have h := dvd_pow_pow_sub_self_of_dvd (r := (X : K[X])) (p := p ^ f) (one_dvd e)
    simpa using h
  have hKe : 1 < (p ^ f) ^ e := Nat.one_lt_pow (by omega) hQ1
  have hbig0 : (X ^ (p ^ f) ^ e - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hKe
  have norms_le_uniformBound : (X ^ (p ^ f) ^ e - X : K[X]).Splits := by
    rw [splits_iff_card_roots, ← hK, FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]
    rfl
  have hP : (X ^ (p ^ f) - X : K[X]).Splits := norms_le_uniformBound.of_dvd hbig0 hdvd
  have hmon : (X ^ (p ^ f) - X : K[X]).Monic := by
    apply Polynomial.monic_X_pow_sub; rw [degree_X]; exact_mod_cast hQ1
  have hsep := galois_poly_separable (K := K) p (p ^ f) (dvd_pow_self p (by omega))
  have hnd := nodup_roots hsep
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
  exact (hP.eq_prod_roots_of_monic hmon).symm

variable {R : Type} [CommRing R] [IsLocalRing R]

lemma res_charP (p : ℕ) (hp : p.Prime) (hm : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)}) :
    CharP (IsLocalRing.ResidueField R) p := by
  rw [CharP.charP_iff_prime_eq_zero hp, ← map_natCast (IsLocalRing.residue R),
    IsLocalRing.residue_eq_zero_iff, hm]
  exact Ideal.subset_span rfl

lemma X_pow_sub_X_sub_prod_subfield_lifts (p f e : ℕ) (hp : p.Prime) (hf : 1 ≤ f) (he : 1 ≤ e)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)})
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    (hQ : Fintype.card (IsLocalRing.ResidueField R) = (p ^ f) ^ e) :
    ∃ w : R[X], X ^ (p ^ f) - X - ∏ a ∈ (X ^ (p ^ f) - X :
        (IsLocalRing.ResidueField R)[X]).roots.toFinset,
      (X - C (Function.surjInv (IsLocalRing.residue_surjective (R := R)) a)) = C (p : R) * w := by
  have := res_charP (R := R) p hp hm
  have h0 : mapRingHom (IsLocalRing.residue R) (X ^ (p ^ f) - X - ∏ a ∈ (X ^ (p ^ f) - X :
        (IsLocalRing.ResidueField R)[X]).roots.toFinset,
      (X - C (Function.surjInv (IsLocalRing.residue_surjective (R := R)) a))) = 0 := by
    simp only [coe_mapRingHom, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_prod, Polynomial.map_C, Function.surjInv_eq]
    rw [sub_prod _ p f e hp hf he hQ, sub_self]
  have h1 := RingHom.mem_ker.mpr h0
  rw [ker_mapRingHom, IsLocalRing.ker_residue, hm, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton'] at h1
  obtain ⟨w, hw⟩ := h1
  exact ⟨w, by rw [← hw, mul_comm]⟩

end TrFib2A
end G
end PadicSections
