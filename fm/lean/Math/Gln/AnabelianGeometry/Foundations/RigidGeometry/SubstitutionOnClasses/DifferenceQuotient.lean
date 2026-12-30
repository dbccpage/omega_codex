import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSubstitution.WeightedUnits
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnClasses.DifferenceQuotientCoefficients
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
section O6eC
variable {r : ℕ} {S K : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] [NormedCommRing K] (L : Lr r S K)

theorem laurentCoeff_mul_congr_on_disc {x x' y y' : K} (d : Fin (r + 1)) (hx : L.co x d = L.co x' d) (hy : L.co y d = L.co y' d) :
    L.co (x * y) d = L.co (x' * y') d :=
  funext fun n => (L.mu x y d n).unique (by rw [hx, hy]; exact L.mu x' y' d n)

theorem laurentCoeff_of_single_neg_one (i : Fin (r + 1)) (x : S) :
    L.co (L.of (Pi.single i (Pi.single (-1) x))) = Pi.single i (Pi.single (-1) x) := by
  refine laurentCoeff_of₂ L _ ⟨‖x‖, fun j n => ?_⟩ (fun j => ?_)
  · by_cases hj : j = i <;> by_cases hn : n = -1 <;> simp [hj, hn]
  · refine (tendsto_const_nhds (x := (0 : S))).congr' ?_
    filter_upwards [eventually_lt_atBot (-1 : ℤ)] with n hn
    by_cases hj : j = i <;> simp [hj, hn.ne]

theorem co_pt_ne (i : Fin (r + 1)) (x : S) {d : Fin (r + 1)} (hd : d ≠ i) : L.co (L.pt i x) d = L.co 1 d := by
  funext m
  rw [Lr.pt, map_sub, Pi.sub_apply, Pi.sub_apply, laurentCoeff_of_single_neg_one]
  simp [hd]

theorem co_pt_eq (i : Fin (r + 1)) (x : S) (m : ℤ) :
    L.co (L.pt i x) i m = L.co 1 i m - if m = -1 then x else 0 := by
  rw [Lr.pt, map_sub, Pi.sub_apply, Pi.sub_apply, laurentCoeff_of_single_neg_one]
  by_cases hm : m = -1 <;> simp [hm]

def DividedDifferenceSeries (U : K) (i : Fin (r + 1)) (x : S) : K :=
  L.of (fun d m => if d = i then DividedDifferenceCoeff (L.co U i) x m else L.co 1 d m)

theorem co_V {U : K} {i : Fin (r + 1)} (hu : ∀ m, ‖L.co U i m‖ ≤ 1) {x : S} (hx : ‖x‖ < 1) :
    L.co (DividedDifferenceSeries L U i x) = fun d m => if d = i then DividedDifferenceCoeff (L.co U i) x m else L.co 1 d m := by
  refine laurentCoeff_of_of_nonneg_support L _ 1 (fun d m => ?_) (fun d m hm => ?_)
  · split_ifs
    · exact norm_dividedDifferenceCoeff_le_one hu hx m
    · rw [laurentCoeff_one₂]; split_ifs <;> simp
  · split_ifs
    · exact dividedDifferenceCoeff_of_neg _ _ hm
    · rw [laurentCoeff_one₂, if_neg hm.ne]

theorem coeff_point_mul_dividedDifferenceSeries_of_ne {U : K} {i : Fin (r + 1)} (hu : ∀ m, ‖L.co U i m‖ ≤ 1) {x : S} (hx : ‖x‖ < 1)
    {d : Fin (r + 1)} (hd : d ≠ i) : L.co (L.pt i x * DividedDifferenceSeries L U i x) d = L.co 1 d := by
  have h2 : L.co (DividedDifferenceSeries L U i x) d = L.co 1 d := by rw [co_V L hu hx]; simp [hd]
  rw [laurentCoeff_mul_congr_on_disc L d (co_pt_ne L i x hd) h2, one_mul]

theorem coeff_point_mul_dividedDifferenceSeries_self {U : K} {i : Fin (r + 1)} (hu : ∀ m, ‖L.co U i m‖ ≤ 1) (hU : ∀ m, m < 0 → L.co U i m = 0)
    {x : S} (hx : ‖x‖ < 1) :
    L.co (L.pt i x * DividedDifferenceSeries L U i x) i = L.co (LaurentParameterInv L * (U - L.c (L.ev U i x))) i := by
  funext m
  have hsupp : ∀ k ∉ ({0, -1} : Finset ℤ), L.co (L.pt i x) i k = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [co_pt_eq, laurentCoeff_one₂, if_neg hk.1, if_neg hk.2, sub_zero]
  rw [co_mul_fin L _ i _ hsupp m, Finset.sum_pair (by norm_num), coeff_laurentParameterInv_mul, map_sub, Pi.sub_apply,
    Pi.sub_apply, co_pt_eq, co_pt_eq, laurentCoeff_one₂, laurentCoeff_one₂, laurentCoeff_const, co_V L hu hx]
  simp only [if_true, sub_zero, sub_neg_eq_add]
  have hev : L.ev U i x = L.co U i 0 + x * DividedDifferenceCoeff (L.co U i) x 0 := tsum_eq_add_mul_dividedDifferenceCoeff hu hx
  rcases lt_trichotomy m (-1) with hm | hm | hm
  · rw [dividedDifferenceCoeff_of_neg _ _ (by omega : m < 0), dividedDifferenceCoeff_of_neg _ _ (by omega : m + 1 < 0), hU (m + 1) (by omega),
      if_neg (by omega : m + 1 ≠ 0)]
    simp
  · subst hm
    rw [dividedDifferenceCoeff_of_neg _ _ (by norm_num : (-1 : ℤ) < 0), hev]
    norm_num
  · rw [dividedDifferenceCoeff_recurrence hu hx (by omega : 0 ≤ m), if_neg (by omega : m + 1 ≠ 0)]
    norm_num

end O6eC
end PadicSections.G.LocalCurveModels
