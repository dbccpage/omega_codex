import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.FrobeniusSumTorsion
open Polynomial

theorem trace_one {R : Type} [CommRing R] {n : ℕ} {Q : R[X]} (hQ : Q.Monic) (hd : Q.natDegree = n + 1)
    (hu : IsUnit (Q.eval (-1))) (I : Ideal R)
    (H : ∀ a : ℕ, (∑ i : Fin (n + 1), ((X ^ i.1 * (1 + X) ^ (a + 1)) %ₘ Q).coeff i) -
      (∑ i : Fin (n + 1), ((X ^ i.1 * (1 + X)) %ₘ Q).coeff i) ∈ I) :
    (∑ i : Fin (n + 1), ((X ^ i.1 * (1 + X)) %ₘ Q).coeff i) - ((n : R) + 1) ∈ I := by
  obtain ⟨φ, hφ⟩ : ∃ φ : R[X] →ₗ[R] R, ∀ f, φ f = ∑ i : Fin (n + 1), ((X ^ i.1 * f) %ₘ Q).coeff i :=
    ⟨∑ i : Fin (n + 1), (lcoeff R i) ∘ₗ (modByMonicHom Q) ∘ₗ (LinearMap.mulLeft R (X ^ i.1)), fun f => by simp⟩
  simp only [← hφ] at H ⊢
  have step : ∀ a : ℕ, φ (X * (1 + X) ^ (a + 1)) ∈ I := fun a => by
    have := sub_mem (H (a + 1)) (H a)
    rwa [sub_sub_sub_cancel_right, ← map_sub,
      show (1 + X : R[X]) ^ (a + 1 + 1) - (1 + X) ^ (a + 1) = X * (1 + X) ^ (a + 1) by ring] at this
  have all : ∀ f : R[X], φ (X * (1 + X) * f) ∈ I := fun f => by
    obtain ⟨g, rfl⟩ : ∃ g : R[X], f = g.comp (1 + X) :=
      ⟨f.comp (X - 1), by rw [comp_assoc]; simp⟩
    induction g using Polynomial.induction_on' with
    | add a b ha hb => rw [add_comp, mul_add, map_add]; exact add_mem ha hb
    | monomial a c =>
      rw [monomial_comp, show X * (1 + X) * (Polynomial.C c * (1 + X) ^ a) = c • (X * (1 + X) ^ (a + 1)) by
        rw [smul_eq_C_mul]; ring, map_smul]
      exact I.mul_mem_left c (step a)
  have hX : φ X ∈ I := by
    obtain ⟨G, hG⟩ := X_sub_C_dvd_sub_C_eval (a := (-1 : R)) (p := Q)
    have z : φ (X * Q) = 0 := by
      rw [hφ]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [show X ^ i.1 * (X * Q) = Q * (X ^ i.1 * X) by ring,
        (modByMonic_eq_zero_iff_dvd hQ).2 (dvd_mul_right _ _), coeff_zero]
    have e : X * Q = X * (1 + X) * G + Q.eval (-1) • X := by
      rw [smul_eq_C_mul]
      rw [map_neg, map_one] at hG
      linear_combination X * hG
    rw [e, map_add, map_smul] at z
    refine (I.unit_mul_mem_iff_mem hu).1 ?_
    rw [smul_eq_mul] at z
    rw [show Q.eval (-1) * φ X = -φ (X * (1 + X) * G) by linear_combination z]
    exact neg_mem (all G)
  have h1 : φ 1 = (n : R) + 1 := by
    nontriviality R
    rw [hφ]
    simp only [mul_one]
    have : ∀ i : Fin (n + 1), ((X ^ i.1) %ₘ Q).coeff i = (1 : R) := fun i => by
      have l : (X ^ i.1 : R[X]).degree < Q.degree := by
        rw [degree_X_pow, degree_eq_natDegree hQ.ne_zero, hd]
        exact_mod_cast i.2
      rw [(modByMonic_eq_self_iff hQ).2 l, coeff_X_pow_self]
    simp [this]
  rw [map_add, h1]
  simpa using hX

end ArtinAllFieldsProofs.FrobeniusSumTorsion
