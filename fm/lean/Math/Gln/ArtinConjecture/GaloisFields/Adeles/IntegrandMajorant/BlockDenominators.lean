import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.MajorantFiniteBound
variable {R : Type*} [CommRing R] (Ou : Subring R)

def Bd (D : ℕ) (x : R) : Prop := (D : R) * x ∈ Ou

variable {Ou}
theorem Bd.mono {D E : ℕ} {x : R} (h : Bd Ou D x) (hd : D ∣ E) : Bd Ou E x := by
  obtain ⟨q, rfl⟩ := hd
  show ((D * q : ℕ) : R) * x ∈ Ou
  rw [Nat.cast_mul, mul_comm (D : R), mul_assoc]
  exact Ou.mul_mem (natCast_mem Ou q) h

theorem Bd.mul {D E : ℕ} {x y : R} (h : Bd Ou D x) (h' : Bd Ou E y) : Bd Ou (D * E) (x * y) := by
  show ((D * E : ℕ) : R) * (x * y) ∈ Ou
  rw [Nat.cast_mul, mul_mul_mul_comm]
  exact Ou.mul_mem h h'

theorem Bd.sum {D : ℕ} {ι : Type*} (S : Finset ι) {f : ι → R} (h : ∀ i ∈ S, Bd Ou D (f i)) : Bd Ou D (∑ i ∈ S, f i) := by
  show (D : R) * _ ∈ Ou
  rw [Finset.mul_sum]
  exact Ou.sum_mem h

theorem Bd.map (σ : R ≃+* R) (hσ : ∀ x ∈ Ou, σ x ∈ Ou) {D : ℕ} {x : R} (h : Bd Ou D x) : Bd Ou D (σ x) := by
  have := hσ _ h
  rwa [map_mul, map_natCast] at this

theorem bd_one (D : ℕ) : Bd Ou D (1 : R) := by
  show (D : R) * 1 ∈ Ou
  rw [mul_one]; exact natCast_mem Ou D

theorem denominatorBound_matrix_mul {ι κ l : Type*} [Fintype κ] {D E : ℕ} {M : Matrix ι κ R} {M' : Matrix κ l R}
    (h : ∀ i j, Bd Ou D (M i j)) (h' : ∀ i j, Bd Ou E (M' i j)) (i : ι) (j : l) : Bd Ou (D * E) ((M * M') i j) := by
  rw [Matrix.mul_apply]
  exact Bd.sum _ fun p _ => (h i p).mul (h' p j)

theorem bd_adj {m : ℕ} {D : ℕ} {M : Matrix (Fin m) (Fin m) R} (h : ∀ i j, Bd Ou D (M i j)) (i j : Fin m) :
    Bd Ou (D ^ m) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  show ((D ^ m : ℕ) : R) * _ ∈ Ou
  have e : ((D ^ m : ℕ) : R) * (M.updateRow j (Pi.single i 1)).det = ((D : R) • M.updateRow j (Pi.single i 1)).det := by
    rw [Matrix.det_smul, Fintype.card_fin, Nat.cast_pow]
  rw [e, Matrix.det_apply]
  refine Ou.sum_mem fun τ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem (Ou.prod_mem fun p _ => ?_) _
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.updateRow_apply]
  split_ifs
  · by_cases e : p = i
    · subst e; rw [Pi.single_eq_same]; exact bd_one D
    · rw [Pi.single_eq_of_ne e, mul_zero]; exact Ou.zero_mem
  · exact h _ _

theorem bd_mid {m : ℕ} {D : ℕ} (A T : Matrix (Fin m) (Fin m) R) (hT : ∀ i j, Bd Ou D (T i j)) (hdet : A.det = 1)
    (hA : A * (1 + T) = (2 : R) • 1) (i j : Fin m) : Bd Ou (2 * (2 * D) ^ m) (A i j) := by
  have hT1 : ∀ i j, Bd Ou D ((1 + T) i j) := fun i j => by
    show (D : R) * _ ∈ Ou
    rw [Matrix.add_apply, mul_add]
    refine Ou.add_mem ?_ (hT i j)
    rw [Matrix.one_apply]
    split_ifs
    · exact bd_one D
    · rw [mul_zero]; exact Ou.zero_mem
  have hd : (1 + T).det = (2 : R) ^ m := by
    have := congrArg Matrix.det hA
    rw [det_mul, hdet, one_mul, det_smul, det_one, mul_one, Fintype.card_fin] at this
    exact this
  have e : (2 : R) ^ m • A = (2 : R) • (1 + T).adjugate := by
    have := congrArg (fun M => M * (1 + T).adjugate) hA
    simp only [Matrix.mul_assoc, Matrix.mul_adjugate, hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul] at this
    exact this
  have e' : (2 : R) ^ m * A i j = 2 * (1 + T).adjugate i j := congrFun (congrFun e i) j
  show ((2 * (2 * D) ^ m : ℕ) : R) * A i j ∈ Ou
  have e2 : ((2 * (2 * D) ^ m : ℕ) : R) * A i j = 2 * ((D : R) ^ m * ((2 : R) ^ m * A i j)) := by
    push_cast; ring
  rw [e2, e']
  have h := bd_adj hT1 i j
  have hh : ((D ^ m : ℕ) : R) * (1 + T).adjugate i j ∈ Ou := h
  rw [Nat.cast_pow] at hh
  have e3 : (2 : R) * ((D : R) ^ m * (2 * (1 + T).adjugate i j)) = ((4 : ℕ) : R) * ((D : R) ^ m * (1 + T).adjugate i j) := by
    push_cast; ring
  rw [e3]
  exact Ou.mul_mem (natCast_mem Ou 4) hh

theorem sum_fin_three_blocks {N r m : ℕ} (h : N = r + m + r) (f : Fin N → R) :
    ∑ l, f l = (∑ p : Fin r, f ⟨p.val, by omega⟩) + (∑ p : Fin m, f ⟨r + p.val, by omega⟩) +
      ∑ p : Fin r, f ⟨r + m + p.val, by omega⟩ := by
  subst h
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  rfl

theorem core (σ : R ≃+* R) (hσσ : ∀ x, σ (σ x) = x) (hσ : ∀ x ∈ Ou, σ x ∈ Ou) {N r m : ℕ} (hN : N = r + m + r)
    (hr : 1 ≤ r) (U s : Matrix (Fin N) (Fin N) R) (a a' : Matrix (Fin r) (Fin r) R) (ha : a' * a = 1) (ha' : a * a' = 1)
    (hd : ∀ i, U i i = 1) (hl : ∀ i j : Fin N, j < i → U i j = 0)
    (hlast : ∀ i j : Fin N, r + m ≤ i.val → i ≠ j → U i j = 0) (hfirst : ∀ i j : Fin N, j.val < r → i ≠ j → U i j = 0)
    (hanti : ∀ i j : Fin N, r ≤ i.val → j.val < r + m → i < j → σ (U i j) = -U i j)
    (z : R) (hz : z * σ z = 1) (L E : ℕ) (hzs : ∀ i j, Bd Ou L (z * s i j)) (hE : ∀ i j, Bd Ou E (a' i j))
    (hbot : ∀ (p : Fin r) (j : Fin N), s ⟨r + m + p.val, by omega⟩ j = σ (∑ q : Fin r, a p q * U ⟨q.val, by omega⟩ j))
    (hmid : ∀ (i : Fin m) (j : Fin N), ∑ l, U ⟨r + i.val, by omega⟩ l * s l j = σ (U ⟨r + i.val, by omega⟩ j)) :
    ∀ i j : Fin N, i < j → Bd Ou ((2 * L * E) ^ (4 * N + 8)) (U i j) := by
  set s1 : Fin r → Fin N := fun p => ⟨p.val, by omega⟩ with hs1
  set s2 : Fin m → Fin N := fun p => ⟨r + p.val, by omega⟩ with hs2
  set s3 : Fin r → Fin N := fun p => ⟨r + m + p.val, by omega⟩ with hs3
  have hbot' : ∀ p j, σ (s (s3 p) j) = ∑ q, a p q * U (s1 q) j := fun p j => by
    rw [show s (s3 p) j = _ from hbot p j, hσσ]
  have hU1 : ∀ p q, U (s1 p) (s1 q) = if p = q then 1 else 0 := fun p q => by
    by_cases e : p = q
    · subst e; rw [hd, if_pos rfl]
    · rw [if_neg e]; exact hfirst _ _ q.isLt fun h => e (by simpa [hs1, Fin.ext_iff] using h)
  have hs31 : ∀ p q, s (s3 p) (s1 q) = σ (a p q) := fun p q => by
    rw [show s (s3 p) (s1 q) = _ from hbot p _]
    congr 1
    show ∑ x, a p x * U (s1 x) (s1 q) = _
    simp [hU1]
  have hσa' : ∀ i j, Bd Ou E (σ (a' i j)) := fun i j => (hE i j).map σ hσ
  have hzb : Bd Ou (L * E) z := by
    let i0 : Fin r := ⟨0, by omega⟩
    have h1 : ∑ q, σ (a i0 q) * σ (a' q i0) = 1 := by
      have := congrArg σ (congrFun (congrFun ha' i0) i0)
      rw [Matrix.mul_apply, map_sum, Matrix.one_apply_eq, map_one] at this
      simpa only [map_mul] using this
    have : z = ∑ q, (z * s (s3 i0) (s1 q)) * σ (a' q i0) := by
      calc z = z * ∑ q, σ (a i0 q) * σ (a' q i0) := by rw [h1, mul_one]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by rw [hs31]; ring
    rw [this]
    exact Bd.sum _ fun q _ => (hzs _ _).mul (hσa' _ _)
  have hs : ∀ i j, Bd Ou (L * E * L) (s i j) := fun i j => by
    have e : s i j = σ z * (z * s i j) := by rw [← mul_assoc, mul_comm (σ z) z, hz, one_mul]
    rw [e]; exact (hzb.map σ hσ).mul (hzs i j)
  have hU12 : ∀ p j, Bd Ou (E * (L * E * L)) (U (s1 p) j) := fun p j => by
    have : U (s1 p) j = ∑ q, a' p q * σ (s (s3 q) j) := by
      calc U (s1 p) j = ∑ x, (1 : Matrix (Fin r) (Fin r) R) p x * U (s1 x) j := by simp [Matrix.one_apply]
        _ = ∑ x, ∑ q, a' p q * (a q x * U (s1 x) j) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← ha, Matrix.mul_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun q _ => by rw [mul_assoc]
        _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ => by rw [hbot', Finset.mul_sum]
    rw [this]
    exact Bd.sum _ fun q _ => (hE p q).mul ((hs _ j).map σ hσ)
  set A : Matrix (Fin m) (Fin m) R := U.submatrix s2 s2 with hA
  set B : Matrix (Fin m) (Fin r) R := U.submatrix s2 s3 with hB
  set V : Matrix (Fin r) (Fin m) R := (U.submatrix s1 s2).map σ with hV
  have hrow : ∀ (i : Fin m) j, (A * s.submatrix s2 id) i j + (B * s.submatrix s3 id) i j = σ (U (s2 i) j) := fun i j => by
    rw [show σ (U (s2 i) j) = _ from (hmid i j).symm, sum_fin_three_blocks hN, Matrix.mul_apply, Matrix.mul_apply]
    rw [show (∑ p : Fin r, U ⟨r + i.val, by omega⟩ ⟨p.val, by omega⟩ * s ⟨p.val, by omega⟩ j) = 0 from
      Finset.sum_eq_zero fun p _ => by rw [hl _ _ (by rw [Fin.lt_def]; simp only; omega), zero_mul], zero_add]
    rfl
  have e21 : A * s.submatrix s2 s1 + B * a.map σ = 0 := by
    ext i q
    have h := hrow i (s1 q)
    rw [hl _ _ (by rw [Fin.lt_def]; simp only [hs1, hs2]; omega), map_zero] at h
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.map_apply] at h ⊢
    simpa only [hs31] using h
  have e22 : A * s.submatrix s2 s2 + B * (a.map σ * V) = A.map σ := by
    have e : s.submatrix s3 s2 = a.map σ * V := by
      ext p q
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.map_apply, hV]
      rw [show s (s3 p) (s2 q) = _ from hbot p _, map_sum]
      exact Finset.sum_congr rfl fun x _ => map_mul σ _ _
    rw [← e]
    ext i q
    exact hrow i (s2 q)
  have hbar : A.map σ = (2 : R) • 1 - A := by
    ext i q
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hA, Matrix.submatrix_apply, smul_eq_mul]
    rcases lt_trichotomy i q with h | h | h
    · rw [if_neg h.ne, mul_zero, zero_sub]
      exact hanti _ _ (by simp [hs2]) (by simp [hs2]) (by rw [Fin.lt_def] at h ⊢; simp [hs2]; omega)
    · subst h; rw [hd, if_pos rfl, map_one]; ring
    · rw [if_neg h.ne', hl _ _ (by rw [Fin.lt_def] at h ⊢; simp [hs2]; omega)]; simp
  set T : Matrix (Fin m) (Fin m) R := s.submatrix s2 s2 - s.submatrix s2 s1 * V with hT
  have hAT : A * (1 + T) = (2 : R) • 1 := by
    have hBa : B * a.map σ = -(A * s.submatrix s2 s1) := eq_neg_of_add_eq_zero_right e21
    rw [hbar, ← Matrix.mul_assoc, hBa, Matrix.neg_mul, Matrix.mul_assoc] at e22
    rw [hT, Matrix.mul_add, Matrix.mul_one, Matrix.mul_sub]
    linear_combination (norm := abel) e22
  have hdA : A.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · exact Finset.prod_eq_one fun i _ => hd _
    · intro i q h
      exact hl _ _ (by simp only [id, Fin.lt_def] at h; rw [Fin.lt_def]; simp [hs2]; omega)
  set G := L * E * L * (E * (L * E * L)) with hG
  have hTb : ∀ i q, Bd Ou G (T i q) := fun i q => by
    show (G : R) * _ ∈ Ou
    rw [hT, Matrix.sub_apply, mul_sub]
    exact Ou.sub_mem ((hs _ _).mono (dvd_mul_right _ _)) (denominatorBound_matrix_mul (fun i j => hs _ _) (fun i j => (hU12 _ _).map σ hσ) i q)
  have hAb : ∀ i q, Bd Ou (2 * (2 * G) ^ m) (A i q) := bd_mid A T hTb hdA hAT
  have hBb : ∀ i q, Bd Ou (2 * (2 * G) ^ m * (L * E * L) * E) (B i q) := fun i q => by
    have hBe : B = -(A * s.submatrix s2 s1 * a'.map σ) := by
      have h1 : a.map σ * a'.map σ = 1 := by
        rw [← Matrix.map_mul, ha', Matrix.map_one _ (map_zero σ) (map_one σ)]
      calc B = B * (a.map σ * a'.map σ) := by rw [h1, Matrix.mul_one]
        _ = B * a.map σ * a'.map σ := (Matrix.mul_assoc _ _ _).symm
        _ = _ := by rw [eq_neg_of_add_eq_zero_right e21, Matrix.neg_mul]
    rw [hBe, Matrix.neg_apply]
    show _ * -_ ∈ Ou
    rw [mul_neg]
    exact Ou.neg_mem (denominatorBound_matrix_mul (denominatorBound_matrix_mul hAb fun i j => hs _ _) (fun i j => hσa' i j) i q)
  have hdvd : 2 * (2 * G) ^ m * (L * E * L) * E ∣ (2 * L * E) ^ (4 * N + 8) := by
    have h1 : 2 * G ∣ (2 * L * E) ^ 4 := ⟨8 * E, by rw [hG]; ring⟩
    have h2 : 2 * (L * E * L) * E ∣ (2 * L * E) ^ 2 := ⟨2, by ring⟩
    calc 2 * (2 * G) ^ m * (L * E * L) * E = (2 * G) ^ m * (2 * (L * E * L) * E) := by ring
      _ ∣ ((2 * L * E) ^ 4) ^ m * (2 * L * E) ^ 2 := mul_dvd_mul (pow_dvd_pow_of_dvd h1 m) h2
      _ = (2 * L * E) ^ (4 * m + 2) := by rw [← pow_mul, ← pow_add]
      _ ∣ _ := pow_dvd_pow _ (by omega)
  intro i j hij
  rcases lt_or_ge i.val r with hi | hi
  · refine (hU12 ⟨i.val, hi⟩ j).mono (Dvd.dvd.trans ⟨2 * (2 * G) ^ m, by ring⟩ hdvd)
  rcases lt_or_ge i.val (r + m) with hi2 | hi2
  · obtain ⟨i', rfl⟩ : ∃ i', i = s2 i' := ⟨⟨i.val - r, by omega⟩, Fin.ext (by simp [hs2]; omega)⟩
    rcases lt_or_ge j.val (r + m) with hj | hj
    · obtain ⟨j', rfl⟩ : ∃ j', j = s2 j' := ⟨⟨j.val - r, by omega⟩, Fin.ext (by
        simp [hs2]; rw [Fin.lt_def] at hij; simp [hs2] at hij; omega)⟩
      exact (hAb i' j').mono (Dvd.dvd.trans ⟨L * E * L * E, by ring⟩ hdvd)
    · obtain ⟨j', rfl⟩ : ∃ j', j = s3 j' := ⟨⟨j.val - (r + m), by omega⟩, Fin.ext (by simp [hs3]; omega)⟩
      exact (hBb i' j').mono hdvd
  · show _ * _ ∈ Ou
    rw [hlast i j hi2 hij.ne, mul_zero]; exact Ou.zero_mem

end ArtinGaloisProofs.MajorantFiniteBound
