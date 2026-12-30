import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnClasses.DifferenceQuotient
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
section O6eD
variable {r : ℕ} {S K O : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] [NormedCommRing K]
  [NormedCommRing O] {D : PolarGapData r O}

theorem unitClass_mul (C : Ce K) {u v : K} (hu : IsUnit u) (hv : IsUnit v) : C.cl (u * v) = C.cl u + C.cl v := by
  unfold Ce.cl
  rw [dif_pos (hu.mul hv), dif_pos hu, dif_pos hv, ← QuotientAddGroup.mk_add, ← ofMul_mul]
  congr 2
  exact Units.ext (by simp)

theorem principalUnit_isUnit (C : Ce K) {u : K} (hu : U1 u) : IsUnit u := by
  have : CompleteSpace K := C.um.2.1
  have h : ‖1 - u‖ < 1 := by rw [norm_sub_rev]; exact hu
  exact ⟨Units.oneSub (1 - u) h, by simp⟩

theorem cl_B (C : Ce K) {u : K} (hu : U1 u) (hB : u ∈ C.B) (hunit : IsUnit u) : C.cl u = 0 := by
  unfold Ce.cl
  rw [dif_pos hunit]
  refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨?_, Or.inr ?_⟩)
  · simp only [toMul_ofMul, IsUnit.unit_spec]; exact hu
  · simp only [toMul_ofMul, IsUnit.unit_spec]; exact hB

theorem coeff_dividedDifferenceSeries_of_neg (L : Lr r S K) {U : K} {i : Fin (r + 1)} (hu : ∀ m, ‖L.co U i m‖ ≤ 1) {x : S} (hx : ‖x‖ < 1)
    (d : Fin (r + 1)) {m : ℤ} (hm : m < 0) : L.co (DividedDifferenceSeries L U i x) d m = 0 := by
  rw [co_V L hu hx]
  dsimp only
  split_ifs
  · exact dividedDifferenceCoeff_of_neg _ _ hm
  · rw [laurentCoeff_one₂, if_neg hm.ne]

theorem exists_inv_dividedDifferenceSeries (L : Lr r S K) {U : K} {i : Fin (r + 1)} (hu : ∀ m, ‖L.co U i m‖ ≤ 1) (h1 : ‖L.co U i 1‖ = 1)
    {y : S} (hy : ‖y‖ < 1) :
    ∃ W, DividedDifferenceSeries L U i y * W = 1 ∧ ‖W‖ ≤ 1 ∧ ∀ d m, m < 0 → L.co W d m = 0 := by
  have hcoV := co_V L hu hy
  let t : LaurentCoefficientFamily r S := fun d n => if 1 ≤ n then L.co (DividedDifferenceSeries L U i y) d (n - 1) else 0
  have hb : ∀ d n, ‖t d n‖ ≤ 1 := by
    intro d n
    simp only [t]
    split_ifs
    · rw [hcoV]
      dsimp only
      split_ifs
      · exact norm_dividedDifferenceCoeff_le_one hu hy _
      · rw [laurentCoeff_one₂]; split_ifs <;> simp
    · simp
  have h1' : ∀ d, ‖t d 1‖ = 1 := by
    intro d
    simp only [t, le_refl, if_true, sub_self, hcoV]
    split_ifs with hd
    · rw [dividedDifferenceCoeff_recurrence hu hy le_rfl]
      have hlt : ‖y * DividedDifferenceCoeff (L.co U i) y (0 + 1)‖ < ‖L.co U i (0 + 1)‖ := by
        rw [norm_mul, zero_add, h1]
        calc ‖y‖ * ‖DividedDifferenceCoeff (L.co U i) y 1‖ ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left (norm_dividedDifferenceCoeff_le_one hu hy _) (norm_nonneg _)
          _ < 1 := by rw [mul_one]; exact hy
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, zero_add, h1]
    · rw [laurentCoeff_one₂]; simp
  have hV : DividedDifferenceSeries L U i y = L.of (ShiftedCoeffFamily t) := by
    apply laurentCoeff_injective₂ L
    rw [coeff_of_shiftedCoeffFamily L t hb]
    funext d n
    simp only [ShiftedCoeffFamily, t]
    by_cases hn : n < 0
    · rw [if_pos hn]; exact coeff_dividedDifferenceSeries_of_neg L hu hy d hn
    · rw [if_neg hn, if_pos (by omega), add_sub_cancel_right]
  refine ⟨L.of (ShiftedInverseCoeffFamily t), by rw [hV]; exact shiftedCoeffFamily_mul_inverse_eq_one L t h1' hb, ?_, ?_⟩
  · refine norm_le_of_laurentCoeff_le L zero_le_one (fun d n => ?_)
    rw [coeff_of_shiftedInverseCoeffFamily L t h1' hb]
    unfold ShiftedInverseCoeffFamily
    split_ifs
    · simp
    · exact norm_coeff_shiftedPowerSeries_inv_le_one t d (h1' d) (hb d) _
  · intro d m hm
    rw [coeff_of_shiftedInverseCoeffFamily L t h1' hb]
    unfold ShiftedInverseCoeffFamily
    rw [if_pos hm]

theorem mem_powerSeriesSubring_of_coeff_neg_eq_zero (C : PolarGapLaurentChart D S K) {x : K} (h : ∀ d m, m < 0 → C.co x d m = 0) : x ∈ C.B := by
  refine ((C.ft x).2.1).2 (funext fun p => ?_)
  unfold po
  exact h _ _ (by omega)

theorem cl_V (C : PolarGapLaurentChart D S K) {U : K} {i : Fin (r + 1)} (hu : ∀ m, ‖C.co U i m‖ ≤ 1) (h1 : ‖C.co U i 1‖ = 1)
    {x y : S} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    IsUnit (DividedDifferenceSeries C.toLr U i x) ∧ IsUnit (DividedDifferenceSeries C.toLr U i y) ∧
      C.toCe.cl (DividedDifferenceSeries C.toLr U i x) = C.toCe.cl (DividedDifferenceSeries C.toLr U i y) := by
  obtain ⟨W, hW, hWn, hWneg⟩ := exists_inv_dividedDifferenceSeries C.toLr hu h1 hy
  set Vx := DividedDifferenceSeries C.toLr U i x
  set Vy := DividedDifferenceSeries C.toLr U i y
  have hVy : IsUnit Vy := ⟨⟨Vy, W, hW, by rw [mul_comm]; exact hW⟩, rfl⟩
  have hdiff : ‖Vx - Vy‖ ≤ max ‖x‖ ‖y‖ := by
    refine norm_le_of_laurentCoeff_le C.toLr (le_max_of_le_left (norm_nonneg x)) (fun d m => ?_)
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, co_V C.toLr hu hx, co_V C.toLr hu hy]
    dsimp only
    split_ifs
    · exact norm_dividedDifferenceCoeff_sub_le_max hu hx hy m
    · simp only [sub_self, norm_zero]; exact le_max_of_le_left (norm_nonneg x)
  have hU1 : U1 (Vx * W) := by
    unfold U1
    have : Vx * W - 1 = (Vx - Vy) * W := by rw [sub_mul, hW]
    rw [this]
    calc ‖(Vx - Vy) * W‖ ≤ ‖Vx - Vy‖ * ‖W‖ := norm_mul_le _ _
      _ ≤ max ‖x‖ ‖y‖ * 1 := mul_le_mul hdiff hWn (norm_nonneg _) (le_max_of_le_left (norm_nonneg x))
      _ < 1 := by rw [mul_one]; exact max_lt hx hy
  have hB : Vx * W ∈ C.B := C.B.mul_mem (mem_powerSeriesSubring_of_coeff_neg_eq_zero C (fun d m hm => coeff_dividedDifferenceSeries_of_neg C.toLr hu hx d hm))
    (mem_powerSeriesSubring_of_coeff_neg_eq_zero C hWneg)
  have hXW : IsUnit (Vx * W) := principalUnit_isUnit C.toCe hU1
  have hVx : IsUnit Vx := isUnit_of_mul_isUnit_left hXW
  have heq : Vx = (Vx * W) * Vy := by rw [mul_assoc, mul_comm W, hW, mul_one]
  refine ⟨hVx, hVy, ?_⟩
  rw [heq, unitClass_mul C.toCe hXW hVy, cl_B C.toCe hU1 hB hXW, zero_add]

end O6eD
end PadicSections.G.LocalCurveModels
