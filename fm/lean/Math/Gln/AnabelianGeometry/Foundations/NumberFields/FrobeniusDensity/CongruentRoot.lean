import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.FiniteRamification

noncomputable section

namespace PadicSections
namespace G
namespace Nf0Fix

open NumberField Polynomial

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem coeff_mem {P : K[X]} {v : ValuationSubring K}
    (hv : v ∉ ⋃ i ∈ P.support, {v : ValuationSubring K | P.coeff i ∉ v}) (i : ℕ) : P.coeff i ∈ v := by
  by_cases hi : i ∈ P.support
  · by_contra h
    exact hv (Set.mem_biUnion hi h)
  · rw [Polynomial.notMem_support_iff.mp hi]; exact v.zero_mem

theorem finite_valuationSubrings_coeff_notMem (P : K[X]) :
    (⋃ i ∈ P.support, {v : ValuationSubring K | P.coeff i ∉ v}).Finite :=
  P.support.finite_toSet.biUnion fun _ _ => InertiaFixesOffFinite.finite_valuationSubrings_notMem _

omit [NumberField K] in
theorem aeval_mem (w : ValuationSubring (HE.Cl K)) {P : K[X]}
    (hP : HE.below w ∉ ⋃ i ∈ P.support, {v : ValuationSubring K | P.coeff i ∉ v})
    {x : HE.Cl K} (hx : x ∈ w) : aeval x P ∈ w := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (ValuationSubring.mem_comap.mp (coeff_mem hP i)) (pow_mem hx i)

theorem fix_off (x : HE.Cl K) : ∃ T : Set (ValuationSubring K), T.Finite ∧
    ∀ w : ValuationSubring (HE.Cl K), HE.below w ∉ T → x ∈ w ∧
      ∀ y : HE.Cl K, aeval y (minpoly K x) = 0 → w.valuation (x - y) < 1 → y = x := by
  classical
  have hi : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hsep : (minpoly K x).Separable := Algebra.IsSeparable.isSeparable K x
  obtain ⟨a, b, hab⟩ := hsep
  refine ⟨(⋃ i ∈ (minpoly K x).support, {v : ValuationSubring K | (minpoly K x).coeff i ∉ v}) ∪
    (⋃ i ∈ b.support, {v : ValuationSubring K | b.coeff i ∉ v}),
    (finite_valuationSubrings_coeff_notMem _).union (finite_valuationSubrings_coeff_notMem _), fun w hw => ?_⟩
  have hwf := fun h => hw (Or.inl h)
  have hwb := fun h => hw (Or.inr h)
  set F := (minpoly K x).map (algebraMap K (HE.Cl K)) with hF
  have hFm : F.Monic := (minpoly.monic hi).map _
  have hroot : ∀ r, aeval r (minpoly K x) = 0 → r ∈ w := by
    intro r hr
    refine HR.mem_valuationSubring_of_monic_root₄ w F hFm (fun j => ?_) r ?_
    · rw [coeff_map, w.valuation_le_one_iff]; exact ValuationSubring.mem_comap.mp (coeff_mem hwf j)
    · rw [eval_map, ← aeval_def]; exact hr
  have hx : aeval x (minpoly K x) = 0 := minpoly.aeval K x
  have hxw : x ∈ w := hroot x hx
  refine ⟨hxw, fun y hy hlt => ?_⟩
  have hisr : ∀ r, r ∈ F.roots ↔ aeval r (minpoly K x) = 0 := by
    intro r
    rw [mem_roots hFm.ne_zero, IsRoot.def, hF, eval_map, ← aeval_def]
  by_contra hne
  have hder := (IsAlgClosed.splits F).eval_root_derivative hFm ((hisr x).mpr hx)
  have hyr : y ∈ F.roots.erase x := (Multiset.mem_erase_of_ne hne).mpr ((hisr _).mpr hy)
  have hm : x - y ∈ (F.roots.erase x).map (x - ·) := Multiset.mem_map_of_mem _ hyr
  rw [← Multiset.prod_erase hm] at hder
  have hrest : (((F.roots.erase x).map (x - ·)).erase (x - y)).prod ∈ w := by
    refine multiset_prod_mem _ fun z hz => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_mem_erase hz)
    exact sub_mem hxw (hroot r ((hisr r).mp (Multiset.mem_of_mem_erase hr)))
  have hd : w.valuation (eval x (derivative F)) < 1 := by
    rw [hder, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).mpr hrest)) hlt
  have h1 := congrArg (aeval x) hab
  simp only [map_add, map_mul, hx, mul_zero, zero_add, map_one] at h1
  have e : aeval x (derivative (minpoly K x)) = eval x (derivative F) := by
    rw [hF, derivative_map, eval_map, aeval_def]
  rw [e] at h1
  have hb1 : w.valuation (aeval x b) ≤ 1 := (w.valuation_le_one_iff _).mpr (aeval_mem w hwb hxw)
  have := congrArg w.valuation h1
  rw [map_mul, map_one] at this
  have h2 : w.valuation (aeval x b) * w.valuation (eval x (derivative F)) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left' hb1) hd
  rw [this] at h2
  exact lt_irrefl _ h2

end Nf0Fix
end G
end PadicSections
