import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SolutionDefs
import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.CyclicVectorKrylov
open Polynomial ArtinAllFields.EF.RankInduction₂ Matrix

variable {R : Type} [CommRing R] {n : ℕ}

noncomputable def krylovMatrix₄ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (v : Fin (n + 1) → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i l => (A ^ (l : ℕ) *ᵥ v) i

theorem krylov_map {S : Type} [CommRing S] (φ : R →+* S) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (v : Fin (n + 1) → R) : (krylovMatrix₄ A v).map φ = krylovMatrix₄ (A.map φ) (φ ∘ v) := by
  ext i l
  simp only [krylovMatrix₄, Matrix.map_apply, Matrix.of_apply]
  rw [RingHom.map_mulVec, Matrix.map_pow]

theorem aeval_poly (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (c : Fin (n + 1) → R) :
    aeval A (poly c) = ∑ l, c l • A ^ (l : ℕ) := by
  simp only [poly, map_sum, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]

theorem krylov_mulVec (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (v c : Fin (n + 1) → R) :
    krylovMatrix₄ A v *ᵥ c = aeval A (poly c) *ᵥ v := by
  rw [aeval_poly]
  ext i
  simp only [Matrix.mulVec, dotProduct, krylovMatrix₄, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem mul_krylov_apply (P A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (v : Fin (n + 1) → R) (i j : Fin (n + 1)) :
    (P * krylovMatrix₄ A v) i j = ((P * A ^ (j : ℕ)) *ᵥ v) i := by
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, krylovMatrix₄, Matrix.of_apply]

theorem aeval_commute (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (q : R[X]) : Commute (aeval A q) A := by
  have h1 : aeval A q * A = aeval A (q * X) := by rw [map_mul, aeval_X]
  have h2 : A * aeval A q = aeval A (X * q) := by rw [map_mul, aeval_X]
  show aeval A q * A = A * aeval A q
  rw [h1, h2, mul_comm]

noncomputable def gm (χ g : R[X]) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j => ((X ^ (j : ℕ) * g) %ₘ χ).coeff i

theorem poly_coeff_modByMonic [Nontrivial R] {χ : R[X]} (hm : χ.Monic) (hd : χ.natDegree = n + 1) (p : R[X]) :
    poly (n := n) (fun l => (p %ₘ χ).coeff l) = p %ₘ χ := by
  ext i
  simp only [poly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  by_cases hi : i < n + 1
  · rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin (n + 1))]
    · simp
    · intro b _ hb
      have : i ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · symm
      apply coeff_eq_zero_of_degree_lt
      have h1 := degree_modByMonic_lt p hm
      calc (p %ₘ χ).degree < χ.degree := h1
        _ = ((n + 1 : ℕ) : WithBot ℕ) := by rw [degree_eq_natDegree hm.ne_zero, hd]
        _ ≤ (i : WithBot ℕ) := by exact_mod_cast (not_lt.mp hi)
    · intro b _
      have : i ≠ (b : ℕ) := fun h => hi (h ▸ b.2)
      simp [this]

theorem aeval_modByMonic_eq {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R} {χ : R[X]} (hA : aeval A χ = 0) (p : R[X]) :
    aeval A (p %ₘ χ) = aeval A p := by
  conv_rhs => rw [← modByMonic_add_div p χ]
  rw [map_add, map_mul, hA, zero_mul, add_zero]

theorem mul_gm [Nontrivial R] (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (v : Fin (n + 1) → R) {χ : R[X]}
    (hm : χ.Monic) (hd : χ.natDegree = n + 1) (hA : aeval A χ = 0) (g : R[X]) :
    krylovMatrix₄ A v * gm χ g = aeval A g * krylovMatrix₄ A v := by
  ext i j
  have h1 : (krylovMatrix₄ A v * gm (n := n) χ g) i j = (krylovMatrix₄ A v *ᵥ fun l => gm (n := n) χ g l j) i := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [h1, mul_krylov_apply, krylov_mulVec]
  simp only [gm, Matrix.of_apply]
  rw [poly_coeff_modByMonic hm hd, aeval_modByMonic_eq hA, mul_comm, map_mul, map_pow, aeval_X]

theorem trace_aeval_eq [Nontrivial R] (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (v : Fin (n + 1) → R) {χ : R[X]}
    (hm : χ.Monic) (hd : χ.natDegree = n + 1) (hA : aeval A χ = 0)
    (hδ : ∀ y : R, (krylovMatrix₄ A v).det * y = 0 → y = 0) (g : R[X]) :
    (aeval A g).trace = ∑ i : Fin (n + 1), ((X ^ (i : ℕ) * g) %ₘ χ).coeff i := by
  have key : ((krylovMatrix₄ A v).det • aeval A g).trace = ((krylovMatrix₄ A v).det • gm (n := n) χ g).trace := by
    calc ((krylovMatrix₄ A v).det • aeval A g).trace = (aeval A g * ((krylovMatrix₄ A v).det • 1)).trace := by
          rw [Matrix.mul_smul, Matrix.mul_one]
      _ = (aeval A g * (krylovMatrix₄ A v * (krylovMatrix₄ A v).adjugate)).trace := by rw [Matrix.mul_adjugate]
      _ = ((krylovMatrix₄ A v).adjugate * (aeval A g * krylovMatrix₄ A v)).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = ((krylovMatrix₄ A v).adjugate * (krylovMatrix₄ A v * gm χ g)).trace := by rw [mul_gm A v hm hd hA]
      _ = ((krylovMatrix₄ A v).det • gm χ g).trace := by
          rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  simp only [Matrix.trace_smul, smul_eq_mul] at key
  have h0 := hδ ((aeval A g).trace - (gm (n := n) χ g).trace) (by rw [mul_sub, key, sub_self])
  rw [sub_eq_zero] at h0
  rw [h0]
  simp only [Matrix.trace, Matrix.diag, gm, Matrix.of_apply]

theorem smul_eq_aeval_of_commute (A D : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (v : Fin (n + 1) → R)
    (hAD : Commute A D) (hδ : ∀ y : R, (krylovMatrix₄ A v).det * y = 0 → y = 0) :
    ∃ c : Fin (n + 1) → R, (krylovMatrix₄ A v).det • D = aeval A (poly c) := by
  refine ⟨(krylovMatrix₄ A v).adjugate *ᵥ (D *ᵥ v), ?_⟩
  set P := aeval A (poly ((krylovMatrix₄ A v).adjugate *ᵥ (D *ᵥ v))) with hP
  have hPv : P *ᵥ v = (krylovMatrix₄ A v).det • (D *ᵥ v) := by
    rw [hP, ← krylov_mulVec, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have hPA : Commute P A := aeval_commute A _
  have hcol : P * krylovMatrix₄ A v = ((krylovMatrix₄ A v).det • D) * krylovMatrix₄ A v := by
    ext i j
    rw [mul_krylov_apply, mul_krylov_apply, ((hPA.pow_right (j : ℕ)).eq), ← Matrix.mulVec_mulVec, hPv,
      Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      ((hAD.pow_left (j : ℕ)).eq)]
  have h2 : (krylovMatrix₄ A v).det • P = (krylovMatrix₄ A v).det • ((krylovMatrix₄ A v).det • D) := by
    calc (krylovMatrix₄ A v).det • P = P * (krylovMatrix₄ A v * (krylovMatrix₄ A v).adjugate) := by
          rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      _ = ((krylovMatrix₄ A v).det • D) * (krylovMatrix₄ A v * (krylovMatrix₄ A v).adjugate) := by rw [← Matrix.mul_assoc, hcol, Matrix.mul_assoc]
      _ = (krylovMatrix₄ A v).det • ((krylovMatrix₄ A v).det • D) := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  ext i j
  have := congr_fun (congr_fun h2 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  have h3 := hδ (P i j - (krylovMatrix₄ A v).det * D i j) (by rw [mul_sub, this, sub_self])
  rw [sub_eq_zero] at h3
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact h3.symm

theorem eq_zero_of_mulVec_eq_zero' (H : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (c : Fin (n + 1) → R)
    (hH : ∀ y : R, H.det * y = 0 → y = 0) (h : H *ᵥ c = 0) : c = 0 := by
  have : H.det • c = 0 := by
    rw [← Matrix.one_mulVec c, ← Matrix.smul_mulVec, ← Matrix.adjugate_mul, ← Matrix.mulVec_mulVec, h,
      Matrix.mulVec_zero]
  ext i
  exact hH _ (by simpa using congr_fun this i)

end ArtinAllFieldsProofs.CyclicVectorKrylov
