import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.FoldingSteps
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.InertLocalField
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.RowSubstitution
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r : ℕ}

theorem act_mul (s g M : Matrix (Fin n) (Fin n) Q.x.K) : Q.act s (g * M) = Q.act (Q.act s g) M := by
  simp only [QL.act, QL.entrywiseConjugate, Matrix.mul_inv_rev, Matrix.map_mul, Matrix.mul_assoc]

theorem sum_lo (hr : r ≤ n) (f : Fin n → Q.x.K) (h : ∀ k : Fin n, r ≤ k.val → f k = 0) :
    ∑ k, f k = ∑ k : Fin r, f (Fin.castLE hr k) := by
  rw [show (∑ k : Fin r, f (Fin.castLE hr k)) = ∑ k ∈ Finset.univ.map (Fin.castLEEmb hr), f k from by
    rw [Finset.sum_map]; rfl]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => h k ?_).symm
  by_contra hlt
  exact hk (Finset.mem_map.2 ⟨⟨k.val, not_le.1 hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

theorem ul_apply_of_le_row (A : Matrix (Fin r) (Fin r) Q.x.K) (i k : Fin n) (hi : r ≤ i.val) :
    Q.ul n A i k = if i = k then 1 else 0 := by
  simp only [QL.ul, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

theorem ul_apply_eq_ite_of_le_col (A : Matrix (Fin r) (Fin r) Q.x.K) (k j : Fin n) (hj : r ≤ j.val) :
    Q.ul n A k j = if k = j then 1 else 0 := by
  simp only [QL.ul, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

theorem ul_apply_of_lt_of_lt (A : Matrix (Fin r) (Fin r) Q.x.K) (i j : Fin n) (hi : i.val < r) (hj : j.val < r) :
    Q.ul n A i j = A ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
  simp only [QL.ul, Matrix.of_apply]
  rw [dif_pos ⟨hi, hj⟩]

theorem upperLeftEmbedding_one₂ : Q.ul n (1 : Matrix (Fin r) (Fin r) Q.x.K) = 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [QL.ul, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> simp_all [Fin.ext_iff]

theorem upperLeftEmbedding_mul₂ (hr : r ≤ n) (A B : Matrix (Fin r) (Fin r) Q.x.K) : Q.ul n (A * B) = Q.ul n A * Q.ul n B := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  by_cases hi : r ≤ i.val
  · simp only [ul_apply_of_le_row Q _ i _ hi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hj : r ≤ j.val
  · simp only [ul_apply_eq_ite_of_le_col Q _ _ j hj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [sum_lo Q hr _ fun k hk => by rw [ul_apply_eq_ite_of_le_col Q A i k hk, if_neg (by rintro rfl; omega), zero_mul],
    ul_apply_of_lt_of_lt Q _ i j (by omega) (by omega), Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ul_apply_of_lt_of_lt Q A i _ (by omega) (by simp), ul_apply_of_lt_of_lt Q B _ j (by simp) (by omega)]
  rfl

theorem lrU_apply_of_row_lt (b : Tri (n - r) → Q.y.K) (i k : Fin n) (hi : i.val < r) :
    Q.lrU n r b i k = if i = k then 1 else 0 := by
  simp only [QL.lrU, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

theorem lrU_apply_of_col_lt (b : Tri (n - r) → Q.y.K) (k j : Fin n) (hj : j.val < r) :
    Q.lrU n r b k j = if k = j then 1 else 0 := by
  simp only [QL.lrU, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

theorem lrU_mul_ul_comm (b : Tri (n - r) → Q.y.K) (A : Matrix (Fin r) (Fin r) Q.x.K) :
    Q.lrU n r b * Q.ul n A = Q.ul n A * Q.lrU n r b := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Eq.trans (b := if i.val < r then Q.ul n A i j else Q.lrU n r b i j) ?_ ?_
  · by_cases hi : i.val < r
    · simp only [hi, if_true, lrU_apply_of_row_lt Q b i _ hi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
    rw [if_neg hi, Finset.sum_eq_single j]
    · by_cases hj : j.val < r
      · rw [lrU_apply_of_col_lt Q b i j hj, if_neg (by rintro rfl; omega), zero_mul]
      · rw [ul_apply_eq_ite_of_le_col Q A j j (by omega), if_pos rfl, mul_one]
    · intro k _ hk
      by_cases hk' : k.val < r
      · rw [lrU_apply_of_col_lt Q b i k hk', if_neg (by rintro rfl; omega), zero_mul]
      · rw [ul_apply_of_le_row Q A k j (by omega), if_neg hk, mul_zero]
    · simp
  · by_cases hi : i.val < r
    · rw [if_pos hi, Finset.sum_eq_single j]
      · by_cases hj : j.val < r
        · rw [lrU_apply_of_row_lt Q b j j hj, if_pos rfl, mul_one]
        · rw [ul_apply_eq_ite_of_le_col Q A i j (by omega), if_neg (by rintro rfl; omega), zero_mul]
      · intro k _ hk
        by_cases hk' : k.val < r
        · rw [lrU_apply_of_row_lt Q b k j hk', if_neg hk, mul_zero]
        · rw [ul_apply_eq_ite_of_le_col Q A i k (by omega), if_neg (by rintro rfl; omega), zero_mul]
      · simp
    · simp only [if_neg hi, ul_apply_of_le_row Q A i _ (not_lt.1 hi), ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]

theorem sX_apply_eq_ite_of_row_lt (X : Fin (n - r) → Fin r → Q.y.K) (i k : Fin n) (hi : i.val < r) :
    Q.sX n r X i k = if i = k then 1 else 0 := by
  simp only [QL.sX, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

theorem sX_apply_eq_ite_of_le_col (X : Fin (n - r) → Fin r → Q.y.K) (k j : Fin n) (hj : r ≤ j.val) :
    Q.sX n r X k j = if k = j then 1 else 0 := by
  simp only [QL.sX, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

theorem sX_apply_lower_left (X : Fin (n - r) → Fin r → Q.y.K) (i j : Fin n) (hi : r ≤ i.val) (hj : j.val < r) :
    Q.sX n r X i j = 2 * Q.δv * Q.e.f (X ⟨i.val - r, by omega⟩ ⟨j.val, hj⟩) := by
  simp only [QL.sX, Matrix.of_apply]
  rw [if_neg (by rintro rfl; omega), dif_pos ⟨hi, hj⟩]

theorem sX_mul_ul_up (hr : r ≤ n) (X : Fin (n - r) → Fin r → Q.y.K) (h : Matrix (Fin r) (Fin r) Q.y.K) :
    Q.sX n r X * Q.ul n (Q.up h) = Q.ul n (Q.up h) * Q.sX n r (fun i => X i ᵥ* h) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hi : i.val < r
  · simp only [sX_apply_eq_ite_of_row_lt Q X i _ hi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_eq_single j]
    · by_cases hj : j.val < r
      · rw [sX_apply_eq_ite_of_row_lt Q _ j j hj, if_pos rfl, mul_one]
      · rw [sX_apply_eq_ite_of_le_col Q _ j j (by omega), if_pos rfl, mul_one]
    · intro k _ hk
      by_cases hk' : k.val < r
      · rw [sX_apply_eq_ite_of_row_lt Q _ k j hk', if_neg hk, mul_zero]
      · rw [ul_apply_eq_ite_of_le_col Q _ i k (by omega), if_neg (by rintro rfl; omega), zero_mul]
    · simp
  · simp only [ul_apply_of_le_row Q _ i _ (not_lt.1 hi), ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hj : j.val < r
    · rw [sX_apply_lower_left Q _ i j (by omega) hj, sum_lo Q hr]
      · calc _ = ∑ k : Fin r, 2 * Q.δv * (Q.e.f (X ⟨i.val - r, by omega⟩ k) * Q.e.f (h k ⟨j.val, hj⟩)) :=
              Finset.sum_congr rfl fun k _ => by
                rw [sX_apply_lower_left Q X i _ (by omega) (by simp), ul_apply_of_lt_of_lt Q _ _ j (by simp) hj]
                simp [QL.up, mul_assoc]
          _ = _ := by simp [Matrix.vecMul, dotProduct, Finset.mul_sum]
      · intro k hk
        rw [ul_apply_of_le_row Q _ k j hk, if_neg (by rintro rfl; omega), mul_zero]
    · simp only [ul_apply_eq_ite_of_le_col Q _ _ j (not_lt.1 hj), mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [sX_apply_eq_ite_of_le_col Q _ i j (by omega), sX_apply_eq_ite_of_le_col Q _ i j (by omega)]

theorem barM_ul_up (h : Matrix (Fin r) (Fin r) Q.y.K) : Q.entrywiseConjugate (Q.ul n (Q.up h)) = Q.ul n (Q.up h) := by
  refine Matrix.ext fun i j => ?_
  simp only [QL.entrywiseConjugate, QL.ul, QL.up, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> first | exact map_one _ | exact map_zero _ | exact ArtinGaloisProofs.InertUnramifiedVector.σe Q _

theorem act_sX_ul_up (hr : r ≤ n) (X : Fin (n - r) → Fin r → Q.y.K) (h : Q.y.G r) :
    Q.act (Q.sX n r X) (Q.ul n (Q.up h.val)) = Q.sX n r (fun i => X i ᵥ* h.val) := by
  have e : Q.ul n (Q.up (h⁻¹).val) * Q.ul n (Q.up h.val) = 1 := by
    rw [← upperLeftEmbedding_mul₂ Q hr, QL.up, QL.up, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), upperLeftEmbedding_one₂]
  rw [QL.act, barM_ul_up, Matrix.mul_assoc, sX_mul_ul_up Q hr, ← Matrix.mul_assoc,
    Matrix.inv_eq_left_inv e, e, Matrix.one_mul]

end ArtinGaloisProofs.RowSubstitution
