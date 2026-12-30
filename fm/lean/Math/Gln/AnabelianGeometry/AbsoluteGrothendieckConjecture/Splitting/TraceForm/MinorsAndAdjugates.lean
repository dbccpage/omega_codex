import Mathlib

namespace AbsoluteGrothendieck.WeightTowerSplitting.Det1
open Matrix
noncomputable section

theorem dvd_of_forall_dvd_mul_of_primitive {Λ : Type*} [CommRing Λ] [IsDomain Λ] [UniqueFactorizationMonoid Λ] {ι : Type*} (g : ι → Λ)
    (hg : ∀ π : Λ, Prime π → ∃ i, ¬ π ∣ g i) (c : Λ) (hc : c ≠ 0) (f : Λ) (h : ∀ i, c ∣ f * g i) : c ∣ f := by
  induction c using UniqueFactorizationMonoid.induction_on_prime generalizing f with
  | h₁ => exact absurd rfl hc
  | h₂ x hx => exact hx.dvd
  | h₃ x π hx hπ ih =>
    obtain ⟨i, hi⟩ := hg π hπ
    have h1 : π ∣ f := ((hπ.dvd_or_dvd (dvd_trans (dvd_mul_right π x) (h i))).resolve_right hi)
    obtain ⟨f', rfl⟩ := h1
    have hx0 : x ≠ 0 := by rintro rfl; exact hc (mul_zero π)
    refine mul_dvd_mul_left π (ih hx0 f' fun j => ?_)
    have := h j
    rw [mul_assoc] at this
    exact (mul_dvd_mul_iff_left hπ.ne_zero).1 this

def columnMinor {Λ : Type*} [CommRing Λ] {n R : ℕ} (N : Fin n → Fin R → Λ) (I : Fin n → Fin R) : Λ :=
  (Matrix.of fun i j => N i (I j)).det

theorem adjugate_mul_apply_eq_columnMinor {Λ : Type*} [CommRing Λ] {n R : ℕ} (N : Fin n → Fin R → Λ) (I : Fin n → Fin R) (j : Fin n)
    (k : Fin R) : ((Matrix.of fun i j => N i (I j)).adjugate * Matrix.of N) j k = columnMinor N (Function.update I j k) := by
  have := congrFun (cramer_eq_adjugate_mulVec (Matrix.of fun i j => N i (I j)) (fun i => N i k)) j
  rw [cramer_apply] at this
  simp only [mulVec, dotProduct] at this
  rw [Matrix.mul_apply]
  simp only [of_apply]
  rw [← this, columnMinor]
  congr 1
  ext i l
  by_cases hl : l = j
  · subst hl; simp [updateCol_apply]
  · simp [updateCol_apply, hl, Function.update_of_ne hl]

def minorBlockMatrix {Λ : Type*} [CommRing Λ] {n e R : ℕ} (N : Fin n → Fin R → Λ) (I : Fin n → Fin R) :
    Matrix (Fin n ⊕ Fin e) (Fin n ⊕ Fin e) Λ := fromBlocks (of fun i j => N i (I j)) 0 0 1
def minorRowsMatrix {Λ : Type*} [CommRing Λ] {n e R : ℕ} (E : Fin e → Fin R → Λ) (lam : (Fin n → Fin R) → Λ)
    (I : Fin n → Fin R) : Matrix (Fin n ⊕ Fin e) (Fin R) Λ :=
  fromRows (of fun j k => lam (Function.update I j k)) (of fun t k => lam I * E t k)
def stackedRowsMatrix {Λ : Type*} [CommRing Λ] {n e R : ℕ} (N : Fin n → Fin R → Λ) (E : Fin e → Fin R → Λ) :
    Matrix (Fin n ⊕ Fin e) (Fin R) Λ := fromRows (of N) (of E)

theorem traceForm_key {Λ : Type*} [CommRing Λ] {n e R : ℕ} (N : Fin n → Fin R → Λ) (E : Fin e → Fin R → Λ)
    (a : Λ) (lam : (Fin n → Fin R) → Λ) (hN : ∀ I, columnMinor N I = a * lam I) (I : Fin n → Fin R) :
    (a * lam I) • stackedRowsMatrix N E = a • (minorBlockMatrix (e := e) N I * minorRowsMatrix E lam I) := by
  have h1 : ∀ i k, ∑ j, N i (I j) * lam (Function.update I j k) * a = a * lam I * N i k := by
    intro i k
    have h2 := congrFun (congrFun (Matrix.mul_assoc (of fun i j => N i (I j))
      (of fun i j => N i (I j)).adjugate (of N)) i) k
    rw [mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.mul_apply] at h2
    simp only [adjugate_mul_apply_eq_columnMinor, hN, of_apply, smul_eq_mul] at h2
    rw [← hN I, columnMinor, h2, Finset.sum_congr rfl]
    intro j _; ring
  ext (i | t) k
  · rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [stackedRowsMatrix, minorBlockMatrix, minorRowsMatrix, fromRows_apply_inl, of_apply, smul_eq_mul,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      fromRows_apply_inr]
    rw [← h1 i k, Finset.mul_sum, Finset.sum_congr rfl]
    intro j _; ring
  · rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    simp [stackedRowsMatrix, minorBlockMatrix, minorRowsMatrix, one_apply]; ring

theorem mul_dvd_pow_mul_det_of_dvd_minors {Λ : Type*} [CommRing Λ] [IsDomain Λ] {n e R : ℕ} (N N' : Fin n → Fin R → Λ)
    (E E' : Fin e → Fin R → Λ) (C : Matrix (Fin R) (Fin R) Λ) (a a' : Λ) (lam lam' : (Fin n → Fin R) → Λ)
    (ha : a ≠ 0) (ha' : a' ≠ 0) (hN : ∀ I, columnMinor N I = a * lam I) (hN' : ∀ I, columnMinor N' I = a' * lam' I)
    (I J : Fin n → Fin R) :
    a * a' ∣ lam I ^ (n + e) * lam' J ^ (n + e) * (stackedRowsMatrix N E * C * (stackedRowsMatrix N' E')ᵀ).det := by
  have hU := traceForm_key N E a lam hN I
  have hV := traceForm_key N' E' a' lam' hN' J
  have hZ : (minorBlockMatrix (e := e) N I).det = a * lam I := by
    rw [minorBlockMatrix, det_fromBlocks_zero₂₁, det_one, mul_one, ← hN I, columnMinor]
  have hZ' : (minorBlockMatrix (e := e) N' J).det = a' * lam' J := by
    rw [minorBlockMatrix, det_fromBlocks_zero₂₁, det_one, mul_one, ← hN' J, columnMinor]
  have e1 : ((a * lam I) • stackedRowsMatrix N E * C * ((a' * lam' J) • stackedRowsMatrix N' E')ᵀ).det =
      (a * lam I) ^ (n + e) * (a' * lam' J) ^ (n + e) * (stackedRowsMatrix N E * C * (stackedRowsMatrix N' E')ᵀ).det := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, det_smul, det_smul]
    simp only [Fintype.card_sum, Fintype.card_fin]; ring
  rw [hU, hV, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, det_smul, det_smul,
    transpose_mul,
    show minorBlockMatrix (e := e) N I * minorRowsMatrix E lam I * C * ((minorRowsMatrix E' lam' J)ᵀ * (minorBlockMatrix (e := e) N' J)ᵀ)
      = minorBlockMatrix (e := e) N I * (minorRowsMatrix E lam I * C * (minorRowsMatrix E' lam' J)ᵀ) * (minorBlockMatrix (e := e) N' J)ᵀ
      by simp only [Matrix.mul_assoc],
    det_mul, det_mul, det_transpose, hZ, hZ'] at e1
  simp only [Fintype.card_sum, Fintype.card_fin] at e1
  have hk : (a * a') ^ (n + e) ≠ 0 := pow_ne_zero _ (mul_ne_zero ha ha')
  refine ⟨lam I * lam' J * (minorRowsMatrix E lam I * C * (minorRowsMatrix E' lam' J)ᵀ).det, mul_left_cancel₀ hk ?_⟩
  linear_combination (-1 : Λ) * e1

end
end AbsoluteGrothendieck.WeightTowerSplitting.Det1
