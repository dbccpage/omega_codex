import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnClasses.DifferenceQuotientClass
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
section O6eE
variable {r : ℕ} {S K O : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] [NormedCommRing K]
  [NormedCommRing O] {D : PolarGapData r O}

theorem coeff_const_mul_pointClass (L : Lr r S K) (s : S) (y : K) (d : Fin (r + 1)) (m : ℤ) :
    L.co (L.c s * y) d m = s * L.co y d m := by
  rw [co_mul_fin L y d {0} (fun i hi => by rw [laurentCoeff_const, if_neg (Finset.notMem_singleton.1 hi)]) m]
  simp [laurentCoeff_const]

theorem coeff_substitution_point (L : Lr r S K) (ζ : K →+* K) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ)
    (hz : ∀ x d m, HasSum (fun n : ℤ => L.co x (π d) n * L.co ((U ^ n : Kˣ) : K) d m) (L.co (ζ x) d m))
    (j : Fin (r + 1)) (w : S) (d : Fin (r + 1)) :
    L.co (ζ (L.pt j w)) d = if π d = j then L.co (1 - L.c w * ((U⁻¹ : Kˣ) : K)) d else L.co 1 d := by
  funext m
  refine (hz _ d m).unique ?_
  have hs : ∀ n ∉ ({0, -1} : Finset ℤ), L.co (L.pt j w) (π d) n * L.co ((U ^ n : Kˣ) : K) d m = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    by_cases h : π d = j
    · rw [h, co_pt_eq, laurentCoeff_one₂, if_neg hn.1, if_neg hn.2, sub_zero, zero_mul]
    · rw [co_pt_ne L j w h, laurentCoeff_one₂, if_neg hn.1, zero_mul]
  rw [show (if π d = j then L.co (1 - L.c w * ((U⁻¹ : Kˣ) : K)) d else L.co 1 d) m =
      ∑ n ∈ ({0, -1} : Finset ℤ), L.co (L.pt j w) (π d) n * L.co ((U ^ n : Kˣ) : K) d m from ?_]
  · exact hasSum_sum_of_ne_finset_zero hs
  rw [Finset.sum_pair (by norm_num), zpow_zero, zpow_neg_one]
  by_cases h : π d = j
  · rw [if_pos h, h, co_pt_eq, co_pt_eq, map_sub, Pi.sub_apply, Pi.sub_apply, coeff_const_mul_pointClass]
    simp [laurentCoeff_one₂]
    ring
  · rw [if_neg h, co_pt_ne L j w h]
    simp [laurentCoeff_one₂]

theorem principalUnit_point_of_norm_lt_one (L : Lr r S K) (i : Fin (r + 1)) {x : S} (hx : ‖x‖ < 1) : U1 (L.pt i x) := by
  unfold U1 Lr.pt
  rw [show (1 - L.of (Pi.single i (Pi.single (-1) x)) - 1 : K) = -L.of (Pi.single i (Pi.single (-1) x)) by ring, norm_neg]
  refine lt_of_le_of_lt (norm_le_of_laurentCoeff_le L (norm_nonneg x) (fun d m => ?_)) hx
  rw [laurentCoeff_of_single_neg_one]
  by_cases hd : d = i <;> by_cases hm : m = -1 <;> simp [hd, hm]

theorem norm_discEval_lt_one (L : Lr r S K) {U : K} {i : Fin (r + 1)} (hu : ∀ m, ‖L.co U i m‖ ≤ 1) (h0 : ‖L.co U i 0‖ < 1)
    {x : S} (hx : ‖x‖ < 1) : ‖L.ev U i x‖ < 1 := by
  rw [Lr.ev, tsum_eq_add_mul_dividedDifferenceCoeff hu hx]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h0 ?_)
  rw [norm_mul]
  calc ‖x‖ * ‖DividedDifferenceCoeff (L.co U i) x 0‖ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left (norm_dividedDifferenceCoeff_le_one hu hx _) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hx

theorem unitClass_substitution_point (C : PolarGapLaurentChart D S K) (ζ : K →+* K) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ)
    (hz : ∀ x d m, HasSum (fun n : ℤ => C.co x (π d) n * C.co ((U ^ n : Kˣ) : K) d m) (C.co (ζ x) d m))
    {i j : Fin (r + 1)} (hij : π i = j) (hu : ∀ m, ‖C.co (U : K) i m‖ ≤ 1) (hU : ∀ m, m < 0 → C.co (U : K) i m = 0)
    (h0 : ‖C.co (U : K) i 0‖ < 1) (h1 : ‖C.co (U : K) i 1‖ = 1) {x y : S} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (hy0 : C.ev (U : K) i y = 0) :
    C.toCe.cl (ζ (C.pt j (C.ev (U : K) i x))) = C.toCe.cl (C.pt i x) - C.toCe.cl (C.pt i y) := by
  have hw : ‖C.ev (U : K) i x‖ < 1 := norm_discEval_lt_one C.toLr hu h0 hx
  have hGA : ζ (C.pt j (C.ev (U : K) i x)) * (C.pt i y * DividedDifferenceSeries C.toLr U i y) = C.pt i x * DividedDifferenceSeries C.toLr U i x := by
    apply laurentCoeff_injective₂ C.toLr
    funext d
    by_cases hd : d = i
    · rw [hd]
      have hG : C.co (ζ (C.pt j (C.ev (U : K) i x))) i = C.co (1 - C.c (C.ev (U : K) i x) * ((U⁻¹ : Kˣ) : K)) i := by
        rw [coeff_substitution_point C.toLr ζ π U hz j _ i, if_pos hij]
      have hA : C.co (C.pt i y * DividedDifferenceSeries C.toLr U i y) i = C.co ((LaurentParameterInv C.toLr : K) * (U : K)) i := by
        rw [coeff_point_mul_dividedDifferenceSeries_self C.toLr hu hU hy, hy0, map_zero, sub_zero]
      rw [laurentCoeff_mul_congr_on_disc C.toLr i hG hA, coeff_point_mul_dividedDifferenceSeries_self C.toLr hu hU hx]
      have hUU : ((U⁻¹ : Kˣ) : K) * (U : K) = 1 := Units.inv_mul U
      have hring : (1 - C.c (C.ev (U : K) i x) * ((U⁻¹ : Kˣ) : K)) * ((LaurentParameterInv C.toLr : K) * (U : K)) =
          (LaurentParameterInv C.toLr : K) * ((U : K) - C.c (C.ev (U : K) i x)) := by
        linear_combination (-(C.c (C.ev (U : K) i x)) * (LaurentParameterInv C.toLr : K)) * hUU
      rw [hring]
    · have hπ : π d ≠ j := fun h => hd (π.injective (h.trans hij.symm))
      have hG : C.co (ζ (C.pt j (C.ev (U : K) i x))) d = C.co 1 d := by
        rw [coeff_substitution_point C.toLr ζ π U hz j _ d, if_neg hπ]
      rw [laurentCoeff_mul_congr_on_disc C.toLr d hG (coeff_point_mul_dividedDifferenceSeries_of_ne C.toLr hu hy hd), one_mul, coeff_point_mul_dividedDifferenceSeries_of_ne C.toLr hu hx hd]
  have hux : IsUnit (C.pt i x) := principalUnit_isUnit C.toCe (principalUnit_point_of_norm_lt_one C.toLr i hx)
  have huy : IsUnit (C.pt i y) := principalUnit_isUnit C.toCe (principalUnit_point_of_norm_lt_one C.toLr i hy)
  obtain ⟨hVx, hVy, hV⟩ := cl_V C hu h1 hx hy
  have hG : IsUnit (ζ (C.pt j (C.ev (U : K) i x))) := (principalUnit_isUnit C.toCe (principalUnit_point_of_norm_lt_one C.toLr j hw)).map ζ
  have h := congrArg C.toCe.cl hGA
  rw [unitClass_mul C.toCe hG (huy.mul hVy), unitClass_mul C.toCe huy hVy, unitClass_mul C.toCe hux hVx, hV,
    ← add_assoc] at h
  exact eq_sub_of_add_eq (add_right_cancel h)

end O6eE
end PadicSections.G.LocalCurveModels
