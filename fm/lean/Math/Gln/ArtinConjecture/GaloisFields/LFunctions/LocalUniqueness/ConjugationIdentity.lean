import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalConvergence.JointDeterminants
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalConvergence.IntegrandSupport
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalUniqueness.CoordinateMeasure
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalDataUniqueness
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.InertUnfolding₂

theorem sum_lt {K : Type} [AddCommMonoid K] {n r : ℕ} (hr : r ≤ n) (f : Fin n → K)
    (hf : ∀ l : Fin n, r ≤ l.val → f l = 0) : ∑ l, f l = ∑ a : Fin r, f ⟨a.val, by omega⟩ := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hr)))]
  · rw [Finset.sum_map]; rfl
  · intro l _ hl
    apply hf
    by_contra hlt
    exact hl (Finset.mem_map.2 ⟨⟨l.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)

section ids
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QS G) {n r : ℕ}

theorem upperLeftBlockEmbed_apply_inside {a : Matrix (Fin r) (Fin r) Q.x.K} {i l : Fin n} (hi : i.val < r) (hl : l.val < r) :
    upperLeftBlockEmbed n a i l = a ⟨i.val, hi⟩ ⟨l.val, hl⟩ := by
  simp only [upperLeftBlockEmbed, Matrix.of_apply, dif_pos (And.intro hi hl)]

theorem upperLeftBlockEmbed_apply_of_row_not_lt {a : Matrix (Fin r) (Fin r) Q.x.K} {i l : Fin n} (hi : ¬ i.val < r) :
    upperLeftBlockEmbed n a i l = if i = l then 1 else 0 := by
  simp only [upperLeftBlockEmbed, Matrix.of_apply, dif_neg (fun h : i.val < r ∧ l.val < r => hi h.1)]

theorem upperLeftBlockEmbed_apply_of_col_not_lt {a : Matrix (Fin r) (Fin r) Q.x.K} {i l : Fin n} (hl : ¬ l.val < r) :
    upperLeftBlockEmbed n a i l = if i = l then 1 else 0 := by
  simp only [upperLeftBlockEmbed, Matrix.of_apply, dif_neg (fun h : i.val < r ∧ l.val < r => hl h.2)]

theorem Y_col (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF : QL.OffBlockIndex n r → Q.x.K) {l j : Fin n} (hj : j.val < r) :
    Q.splitLocalYElement n r bM bF l j = if l = j then 1 else 0 := by
  simp only [QS.splitLocalYElement, Matrix.of_apply]
  split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)

theorem Y_top (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF : QL.OffBlockIndex n r → Q.x.K) {i l : Fin n} (hl : l.val < r) :
    Q.splitLocalYElement n r bM bF i l = if i = l then 1 else 0 := Y_col Q bM bF hl

theorem Y_row (hrn : r + r < n) (P : Q.x.G r) (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF : QL.OffBlockIndex n r → Q.x.K) {i l : Fin n}
    (hi : ¬ i.val < r) : Q.splitLocalYElement n r bM (OuterTopRowAction P hrn bF) i l = Q.splitLocalYElement n r bM bF i l := by
  simp only [QS.splitLocalYElement, Matrix.of_apply]
  split_ifs with h1 h2 h3 <;> try rfl
  simp only [OuterTopRowAction, dif_neg hi]

theorem yU1_topRight_entry (hrn : r + r < n) (P : Q.x.G r) (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF : QL.OffBlockIndex n r → Q.x.K) {i j : Fin n}
    (hi : i.val < r) (hj : ¬ j.val < r) :
    Q.splitLocalYElement n r bM (OuterTopRowAction P hrn bF) i j = ∑ a : Fin r, P.val ⟨i.val, hi⟩ a * Q.splitLocalYElement n r bM bF ⟨a.val, by omega⟩ j := by
  have hij : i ≠ j := fun (e : i = j) => hj (by rw [← e]; exact hi)
  have hc : i < j ∧ ¬ j.val < r ∧ ¬ n - r ≤ i.val := ⟨Fin.lt_def.2 (by omega), hj, by omega⟩
  have hm : ¬ (r ≤ i.val ∧ j.val < n - r) := by omega
  simp only [QS.splitLocalYElement, Matrix.of_apply, if_neg hij, dif_pos hc, dif_neg hm, OuterTopRowAction, dif_pos hi]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha : (⟨a.val, by omega⟩ : Fin n) ≠ j := fun (e : (⟨a.val, by omega⟩ : Fin n) = j) => hj (by rw [← e]; exact a.isLt)
  have hc' : (⟨a.val, by omega⟩ : Fin n) < j ∧ ¬ j.val < r ∧ ¬ n - r ≤ a.val :=
    ⟨Fin.lt_def.2 (show a.val < j.val by omega), hj, by have := a.isLt; omega⟩
  have hm' : ¬ (r ≤ a.val ∧ j.val < n - r) := by have := a.isLt; omega
  rw [if_neg ha, dif_pos hc', dif_neg hm']

theorem conj_id (hrn : r + r < n) (P : Q.x.G r) (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF : QL.OffBlockIndex n r → Q.x.K) :
    upperLeftBlockEmbed n P.val * Q.splitLocalYElement n r bM bF = Q.splitLocalYElement n r bM (OuterTopRowAction P hrn bF) * upperLeftBlockEmbed n P.val := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply]
  by_cases hi : i.val < r
  · by_cases hj : j.val < r
    · rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
      · rw [Y_col Q _ _ hj, Y_top Q _ _ hi, if_pos rfl, if_pos rfl, one_mul, mul_one]
      · intro l _ hl
        by_cases hlr : l.val < r
        · rw [Y_top Q _ _ hlr, if_neg (Ne.symm hl), zero_mul]
        · rw [upperLeftBlockEmbed_apply_of_row_not_lt Q hlr, if_neg (fun (e : l = j) => hlr (by rw [e]; exact hj)), mul_zero]
      · simp
      · intro l _ hl
        rw [Y_col Q _ _ hj, if_neg hl, mul_zero]
      · simp
    · rw [sum_lt (K := Q.x.K) (n := n) (r := r) (by omega) _ (fun l hl => by rw [upperLeftBlockEmbed_apply_of_col_not_lt Q (show ¬ l.val < r by omega),
          if_neg (fun (e : i = l) => by rw [e] at hi; omega), zero_mul]),
        Finset.sum_eq_single j]
      · rw [upperLeftBlockEmbed_apply_of_col_not_lt Q hj, if_pos rfl, mul_one, yU1_topRight_entry Q hrn P bM bF hi hj]
        refine Finset.sum_congr (M := Q.x.K) rfl fun a _ => ?_
        rw [upperLeftBlockEmbed_apply_inside Q hi a.isLt]
      · intro l _ hl
        rw [upperLeftBlockEmbed_apply_of_col_not_lt Q hj, if_neg hl, mul_zero]
      · simp
  · rw [Finset.sum_eq_single i]
    · rw [upperLeftBlockEmbed_apply_of_row_not_lt Q hi, if_pos rfl, one_mul]
      by_cases hj : j.val < r
      · rw [Y_col Q _ _ hj, if_neg (fun (e : i = j) => hi (by rw [e]; exact hj))]
        have hz : ∑ l, Q.splitLocalYElement n r bM (OuterTopRowAction P hrn bF) i l * upperLeftBlockEmbed n P.val l j = (0 : Q.x.K) := by
          refine Finset.sum_eq_zero fun l _ => ?_
          by_cases hl : l.val < r
          · rw [Y_row Q hrn P bM bF hi, Y_top Q _ _ hl, if_neg (fun (e : i = l) => hi (by rw [e]; exact hl)), zero_mul]
          · rw [upperLeftBlockEmbed_apply_of_row_not_lt Q hl, if_neg (fun (e : l = j) => hl (by rw [e]; exact hj)), mul_zero]
        rw [hz]
      · rw [Finset.sum_eq_single j]
        · rw [Y_row Q hrn P bM bF hi, upperLeftBlockEmbed_apply_of_col_not_lt Q hj, if_pos rfl, mul_one]
        · intro l _ hl
          rw [upperLeftBlockEmbed_apply_of_col_not_lt Q hj, if_neg hl, mul_zero]
        · simp
    · intro l _ hl
      rw [upperLeftBlockEmbed_apply_of_row_not_lt Q hi, if_neg (Ne.symm hl), zero_mul]
    · simp

end ids

end ArtinGaloisProofs.LocalDataUniqueness
