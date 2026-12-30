import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.InertLocalSupport
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertSliceCompactSupport
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

theorem cornerBlock_mul_eq_mul {n r : ℕ} (hr : r ≤ n) (A B : Matrix (Fin r) (Fin r) Q.x.K) :
    Q.ul n (A * B) = Q.ul n A * Q.ul n B := by
  refine Matrix.ext fun i j => ?_
  simp only [QL.ul, of_apply, mul_apply]
  by_cases hi : i.val < r
  · by_cases hj : j.val < r
    · rw [dif_pos ⟨hi, hj⟩]
      have e : ∀ l : Fin n, (if h : i.val < r ∧ l.val < r then A ⟨i, h.1⟩ ⟨l, h.2⟩ else if i = l then (1 : Q.x.K) else 0) *
          (if h : l.val < r ∧ j.val < r then B ⟨l, h.1⟩ ⟨j, h.2⟩ else if l = j then 1 else 0) =
          (fun t : ℕ => if h : t < r then A ⟨i, hi⟩ ⟨t, h⟩ * B ⟨t, h⟩ ⟨j, hj⟩ else 0) l.val := by
        intro l
        by_cases hl : l.val < r
        · simp [hi, hj, hl]
        · have h1 : i ≠ l := fun h => hl (h ▸ hi)
          have h2 : l ≠ j := fun h => hl (h ▸ hj)
          simp [hl, h1, h2]
      rw [Finset.sum_congr rfl (fun l _ => e l), Fin.sum_univ_eq_sum_range (fun t : ℕ =>
        if h : t < r then A ⟨i, hi⟩ ⟨t, h⟩ * B ⟨t, h⟩ ⟨j, hj⟩ else 0) n]
      rw [← Finset.sum_subset (Finset.range_mono hr) (fun t _ ht => by
        rw [Finset.mem_range] at ht; simp [ht])]
      rw [← Fin.sum_univ_eq_sum_range (fun t : ℕ =>
        if h : t < r then A ⟨i, hi⟩ ⟨t, h⟩ * B ⟨t, h⟩ ⟨j, hj⟩ else 0) r]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      simp [l.isLt]
    · have hj' : ¬ (i.val < r ∧ j.val < r) := fun h => hj h.2
      rw [dif_neg hj']
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [if_neg hij]
      refine (Finset.sum_eq_zero (fun l _ => ?_)).symm
      by_cases hl : l.val < r
      · have h2 : l ≠ j := fun h => hj (h ▸ hl)
        simp [hl, hj, h2]
      · have h1 : i ≠ l := fun h => hl (h ▸ hi)
        simp [hl, h1]
  · have hi' : ¬ (i.val < r ∧ j.val < r) := fun h => hi h.1
    rw [dif_neg hi']
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro l _ hl
      have : i ≠ l := fun h => hl h.symm
      simp [hi, this]
    · simp

theorem cornerBlock_map_one {n r : ℕ} : Q.ul n (1 : Matrix (Fin r) (Fin r) Q.x.K) = 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [QL.ul, of_apply, one_apply]
  by_cases h : i.val < r ∧ j.val < r
  · rw [dif_pos h]
    by_cases e : i = j
    · subst e; simp
    · have : (⟨i, h.1⟩ : Fin r) ≠ ⟨j, h.2⟩ := fun h' => e (Fin.ext (Fin.mk.inj_iff.1 h'))
      simp [this, e]
  · rw [dif_neg h]

theorem det_inertUnipotent_eq_one (n r : ℕ) (bM : QL.InertMiddleCoordinates n r → Q.y.K) (bF : QL.OffBlockIndex n r → Q.x.K) : (Q.yU n r bM bF).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [QL.yU]
  · intro i j hij
    have h1 : i ≠ j := ne_of_gt hij
    have h2 : ¬ i < j := not_lt.2 hij.le
    simp [QL.yU, h1, h2]

end ArtinGaloisProofs.InertSliceCompactSupport
