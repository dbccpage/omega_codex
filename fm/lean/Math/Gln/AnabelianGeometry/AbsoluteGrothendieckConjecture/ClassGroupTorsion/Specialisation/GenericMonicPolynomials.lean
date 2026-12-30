import Mathlib

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open Polynomial
noncomputable section

theorem exists_certificate_no_common_zero {k : Type} [Field k] [IsAlgClosed k] {σ ι : Type} [Finite σ]
    (s : ι → MvPolynomial σ k) (h : ∀ v : σ → k, ¬ ∀ i, MvPolynomial.aeval v (s i) = 0) :
    ∃ C : Finset k, ∀ A : Subring k, (C : Set k) ⊆ A → ∀ s0 : ι → MvPolynomial σ A,
      (∀ i, MvPolynomial.map A.subtype (s0 i) = s i) → ∀ (L : Type) [Field L]
        (ψ : MvPolynomial σ A →+* L), ¬ ∀ i, ψ (s0 i) = 0 := by
  classical
  have hI : Ideal.span (Set.range s) = ⊤ := by
    by_contra hI
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hI
    obtain ⟨x, rfl⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.1 hM
    exact h x fun i => (MvPolynomial.mem_vanishingIdeal_singleton_iff x _).1
      (hle (Ideal.subset_span ⟨i, rfl⟩))
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ((Ideal.eq_top_iff_one _).1 hI)
  refine ⟨c.support.biUnion fun i => (c i).coeffs, fun A hA s0 hs L _ ψ h0 => ?_⟩
  have h1 : ∀ i, ∃ g : MvPolynomial σ A, i ∈ c.support → MvPolynomial.map A.subtype g = c i := by
    intro i
    by_cases hi : i ∈ c.support
    · obtain ⟨g, hg⟩ := (MvPolynomial.mem_range_map_iff_coeffs_subset (f := A.subtype)
        (x := c i)).2 fun a ha => ⟨⟨a, hA (Finset.mem_biUnion.2 ⟨i, hi, ha⟩)⟩, rfl⟩
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose g hg using h1
  have h2 : ∑ i ∈ c.support, g i * s0 i = 1 := by
    apply MvPolynomial.map_injective A.subtype A.subtype_injective
    rw [map_sum, map_one, ← hc]
    exact Finset.sum_congr rfl fun i hi => by rw [map_mul, hg i hi, hs]; rfl
  have h3 := congrArg ψ h2
  simp [map_sum, h0] at h3

def monicBivariatePolynomial {R : Type} [CommRing R] {m D : ℕ} (v : Fin m × Fin D → R) : R[X][X] :=
  X ^ m + ∑ i : Fin m, C (∑ j : Fin D, C (v (i, j)) * X ^ (j : ℕ)) * X ^ (i : ℕ)

theorem monicBivariatePolynomial_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {m D : ℕ}
    (v : Fin m × Fin D → R) : (monicBivariatePolynomial v).map (mapRingHom f) = monicBivariatePolynomial fun z => f (v z) := by
  simp [monicBivariatePolynomial, Polynomial.map_sum]

theorem gen_monic {R : Type} [CommRing R] {m D : ℕ} (v : Fin m × Fin D → R) :
    (monicBivariatePolynomial v).Monic := monic_X_pow_add (degree_sum_fin_lt _)

theorem natDegree_monicBivariatePolynomial {R : Type} [CommRing R] [Nontrivial R] {m D : ℕ} (v : Fin m × Fin D → R) :
    (monicBivariatePolynomial v).natDegree = m := by
  unfold monicBivariatePolynomial
  rw [natDegree_eq_of_degree_eq_some]
  rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]; exact degree_sum_fin_lt _

theorem monicBivariatePolynomial_coeff_eq {R : Type} [CommRing R] {U : R[X][X]} (hU : U.Monic) {D : ℕ}
    (h : ∀ i j, D ≤ j → (U.coeff i).coeff j = 0) :
    monicBivariatePolynomial (fun z : Fin U.natDegree × Fin D => (U.coeff z.1).coeff z.2) = U := by
  conv_rhs => rw [hU.as_sum, Finset.sum_range]
  unfold monicBivariatePolynomial
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  ext j
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j < D
  · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin D)]
    · simp
    · intro b _ hb
      rw [if_neg fun e => hb (Fin.ext e.symm)]
    · simp
  · rw [h i j (by omega)]
    exact Finset.sum_eq_zero fun b _ => if_neg (by have := b.2; omega)

theorem coeff_coeff_bivariate_swap₂ {R : Type} [CommRing R] (P : R[X][X]) (i j : ℕ) :
    ((Bivariate.swap P).coeff j).coeff i = (P.coeff i).coeff j := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp [coeff_monomial, *]

theorem exists_bound_coeff_coeff_eq_zero {R : Type} [CommRing R] (P : R[X][X]) :
    ∃ D : ℕ, ∀ i j, D ≤ j → (P.coeff i).coeff j = 0 :=
  ⟨(Bivariate.swap P).natDegree + 1, fun i j h => by
    rw [← coeff_coeff_bivariate_swap₂, coeff_eq_zero_of_natDegree_lt (p := Bivariate.swap P) h, coeff_zero]⟩

theorem bound_dvd {R : Type} [CommRing R] [IsDomain R] {P U : R[X][X]} (h0 : P ≠ 0)
    (hd : U ∣ P) {D : ℕ} (h : ∀ i j, D ≤ j → (P.coeff i).coeff j = 0) (i j : ℕ) (hj : D ≤ j) :
    (U.coeff i).coeff j = 0 := by
  have h1 : (Bivariate.swap P).degree < D := (degree_lt_iff_coeff_zero _ _).2 fun m hm => by
    ext n; rw [coeff_coeff_bivariate_swap₂, h n m hm, coeff_zero]
  have h2 := degree_le_of_dvd (map_dvd Bivariate.swap hd) (by simpa using h0)
  rw [← coeff_coeff_bivariate_swap₂, (degree_lt_iff_coeff_zero _ _).1 (h2.trans_lt h1) j hj, coeff_zero]
end
end AbsoluteGrothendieck.ClassGroupPTorsion
