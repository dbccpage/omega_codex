import Gln.ArtinConjecture.GaloisFields.Families.GermDescent.CharpolyOfPower

set_option autoImplicit false

open Polynomial

namespace ArtinGaloisProofs.ReflectedHeckePolynomial

theorem exists_charpoly_pow_of_map_eq_prod {R : Type} [CommRing R] [IsDomain R] {L : Type} [Field L] [IsAlgClosed L] (ι : R →+* L)
    (hι : Function.Injective ι) (f : ℕ) (hf : 0 < f) (H G : R[X]) (hH : H.Monic) (n : ℕ) (hn : H.natDegree = n)
    (β : Fin n → L) (h1 : H.map ι = ∏ i, (X - C (β i))) (h2 : G.map ι = ∏ i, (X - C (β i ^ f))) :
    ∃ (m : ℕ) (M : Matrix (Fin m) (Fin m) R), M.charpoly = H ∧ (M ^ f).charpoly = G := by
  subst hn
  exact exists_charpoly_pow_of_roots ι hι f hf H G hH β h1 h2

theorem reflect_one_sub {R' : Type} [CommRing R'] (a : R') : reflect 1 (1 - C a * X : R'[X]) = X - C a := by
  ext k
  rw [coeff_reflect]
  rcases k with _ | _ | k
  · rw [revAt_le (by norm_num)]
    simp [coeff_X, coeff_one, coeff_C]
  · rw [revAt_le (by norm_num)]
    simp [coeff_X, coeff_one, coeff_C]
  · have h : revAt 1 (k + 2) = k + 2 := by
      change revAtFun 1 (k + 2) = k + 2
      rw [revAtFun, if_neg (by omega)]
    rw [h]
    simp [coeff_X, coeff_one, coeff_C]

theorem natDegree_prod_one_sub_le {R' : Type} [CommRing R'] (N : ℕ) (α : Fin N → R') :
    (∏ i, (1 - C (α i) * X)).natDegree ≤ N := by
  have h : ∀ i, (1 - C (α i) * X).natDegree ≤ 1 := fun i =>
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simpa using natDegree_C_mul_X_pow_le (α i) 1))
  refine (natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  simp

theorem reflect_prod_one_sub {R' : Type} [CommRing R'] : ∀ (N : ℕ) (α : Fin N → R'),
    reflect N (∏ i, (1 - C (α i) * X)) = ∏ i, (X - C (α i))
  | 0, α => by simp
  | N + 1, α => by
    have h1 : (1 - C (α 0) * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simpa using natDegree_C_mul_X_pow_le (α 0) 1))
    have e := reflect_mul (1 - C (α 0) * X) (∏ i : Fin N, (1 - C (α i.succ) * X)) h1
      (natDegree_prod_one_sub_le N fun i => α i.succ)
    rw [Nat.add_comm 1 N] at e
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, e, reflect_one_sub, reflect_prod_one_sub N]

theorem exists_charpoly_pow_of_powRoots {R : Type} [CommRing R] [IsDomain R] {N f : ℕ} (hf : 0 < f) {P Q : R[X]}
    (h : ∀ (L : Type) [Field L] [IsAlgClosed L] (y : R →+* L), ∃ α : Fin N → L,
      P.map y = ∏ i, (1 - C (α i) * X) ∧ Q.map y = ∏ i, (1 - C (α i ^ f) * X))
    (hQ : Q.natDegree = N) :
    ∃ (m : ℕ) (M : Matrix (Fin m) (Fin m) R), M.charpoly = reflect N P ∧ (M ^ f).charpoly = Q.reverse := by
  let L := AlgebraicClosure (FractionRing R)
  let ι : R →+* L := (algebraMap (FractionRing R) L).comp (algebraMap R (FractionRing R))
  have hι : Function.Injective ι :=
    (algebraMap (FractionRing R) L).injective.comp (IsFractionRing.injective R (FractionRing R))
  obtain ⟨α, hP, hQm⟩ := h L ι
  have hPr : (reflect N P).map ι = ∏ i, (X - C (α i)) := by
    rw [← reflect_map, hP, reflect_prod_one_sub]
  have hmon : (reflect N P).Monic := by
    have hm : ((reflect N P).map ι).Monic := by
      rw [hPr]; exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    exact Polynomial.monic_of_injective hι hm
  have hdeg : (reflect N P).natDegree = N := by
    rw [← natDegree_map_eq_of_injective hι, hPr, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have hQr : Q.reverse.map ι = ∏ i, (X - C (α i ^ f)) := by
    rw [Polynomial.reverse, hQ, ← reflect_map, hQm, reflect_prod_one_sub]
  exact exists_charpoly_pow_of_map_eq_prod ι hι f hf _ _ hmon N hdeg α hPr hQr

end ArtinGaloisProofs.ReflectedHeckePolynomial
