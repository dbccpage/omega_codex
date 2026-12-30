import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.OrbitSums
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics

theorem mulVec_apply_zero_eq_add_sum_succ {R : Type} [CommRing R] {n : ℕ} (H : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (c : Fin (n+1) → R) : (H *ᵥ c) 0 = H 0 0 * c 0 + ∑ j : Fin n, H 0 j.succ * c j.succ := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem mulVec_apply_succ_eq_submatrix_mulVec_tail {R : Type} [CommRing R] {n : ℕ} (H : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (hH : ∀ i : Fin n, H i.succ 0 = 0) (c : Fin (n+1) → R) (i : Fin n) :
    (H *ᵥ c) i.succ = (H.submatrix Fin.succ Fin.succ *ᵥ Fin.tail c) i := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hH, Fin.tail]

section
variable {k : Type} [Field k]

theorem isHermiteNormalForm_submatrix_succ {r : ℕ} {H : Matrix (Fin (r+1)) (Fin (r+1)) k[X]} (h : IsHermiteNormalForm₂ H) :
    IsHermiteNormalForm₂ (H.submatrix Fin.succ Fin.succ) := fun i =>
  ⟨(h i.succ).1, fun j => ⟨fun hj => ((h i.succ).2 j.succ).1 (Fin.succ_lt_succ_iff.2 hj),
    fun hj => ((h i.succ).2 j.succ).2 (Fin.succ_lt_succ_iff.2 hj)⟩⟩

theorem hermiteNormalForm_apply_succ_zero {r : ℕ} {H : Matrix (Fin (r+1)) (Fin (r+1)) k[X]} (h : IsHermiteNormalForm₂ H) (i : Fin r) :
    H i.succ 0 = 0 := ((h i.succ).2 0).1 (Fin.succ_pos i)

theorem hermiteNormalForm_det_eq_prod_diag {r : ℕ} {H : Matrix (Fin r) (Fin r) k[X]} (h : IsHermiteNormalForm₂ H) : H.det = ∏ i, H i i :=
  Matrix.det_of_isUpperTriangular (fun i j hij => ((h i).2 j).1 hij)

theorem det_ne_zero_of_hermiteForm {r : ℕ} {H : Matrix (Fin r) (Fin r) k[X]} (h : IsHermiteNormalForm₂ H) : H.det ≠ 0 := by
  rw [hermiteNormalForm_det_eq_prod_diag h]
  exact Finset.prod_ne_zero_iff.2 fun i _ => (h i).1.ne_zero

theorem hermiteNormalForm_eq_zero_of_degree_mulVec_lt : ∀ (r : ℕ) (H : Matrix (Fin r) (Fin r) k[X]), IsHermiteNormalForm₂ H → ∀ c : Fin r → k[X],
    (∀ i, ((H *ᵥ c) i).degree < (H i i).degree) → c = 0 := by
  intro r
  induction r with
  | zero => intro H _ c _; funext i; exact i.elim0
  | succ n ih =>
    intro H h c hc
    have ht : Fin.tail c = 0 := ih _ (isHermiteNormalForm_submatrix_succ h) (Fin.tail c) (fun i => by
      rw [← mulVec_apply_succ_eq_submatrix_mulVec_tail H (hermiteNormalForm_apply_succ_zero h) c i]
      exact hc i.succ)
    have hs : ∀ j : Fin n, c j.succ = 0 := fun j => congrFun ht j
    have h0 : c 0 = 0 := by
      have e := mulVec_apply_zero_eq_add_sum_succ H c
      simp only [hs, mul_zero, Finset.sum_const_zero, add_zero] at e
      by_contra hne
      have h1 := hc 0
      rw [e] at h1
      exact absurd (Polynomial.degree_le_mul_left (H 0 0) hne) (not_le.2 h1)
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact h0
    · exact hs i

theorem hermiteNormalForm_exists_degree_sub_mulVec_lt : ∀ (r : ℕ) (H : Matrix (Fin r) (Fin r) k[X]), IsHermiteNormalForm₂ H → ∀ v : Fin r → k[X],
    ∃ c : Fin r → k[X], ∀ i, (v i - (H *ᵥ c) i).degree < (H i i).degree := by
  intro r
  induction r with
  | zero => intro H _ v; exact ⟨0, fun i => i.elim0⟩
  | succ n ih =>
    intro H h v
    obtain ⟨c', hc'⟩ := ih _ (isHermiteNormalForm_submatrix_succ h) (Fin.tail v)
    refine ⟨Fin.cons ((v 0 - ∑ j : Fin n, H 0 j.succ * c' j) / H 0 0) c', fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [mulVec_apply_zero_eq_add_sum_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have e : v 0 - (H 0 0 * ((v 0 - ∑ j : Fin n, H 0 j.succ * c' j) / H 0 0)
          + ∑ j : Fin n, H 0 j.succ * c' j)
          = (v 0 - ∑ j : Fin n, H 0 j.succ * c' j) % H 0 0 := by
        rw [EuclideanDomain.mod_eq_sub_mul_div]
        ring
      rw [e]
      exact Polynomial.degree_mod_lt _ (h 0).1.ne_zero
    · rw [mulVec_apply_succ_eq_submatrix_mulVec_tail H (hermiteNormalForm_apply_succ_zero h), Fin.tail_cons]
      exact hc' i

end
