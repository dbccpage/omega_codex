import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Conjugacy.IntegralTails

noncomputable section

namespace PadicSections.G
namespace ValConjDet

open ValConjCore

variable {M K : Type} [Field M] [Field K] [Algebra M K]

theorem tail_succ {R : Type} [CommRing R] [Algebra R K] (a : ℕ → R) (x : K) {m n : ℕ}
    (h : m + 1 ≤ n) :
    tail a x m n = algebraMap R K (a (m + 1)) * x + x * tail a x (m + 1) n := by
  unfold tail
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.mul_sum]
  congr 1
  · rw [show m + 1 - m = 1 by omega, pow_one]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have := (Finset.mem_Ico.1 hi).1
    rw [mul_left_comm, ← pow_succ', show i - (m + 1) + 1 = i - m by omega]

theorem mem_of_int (S : Subring K) (V : ValuationSubring K) (hSV : S ≤ V.toSubring) {y : K}
    (hy : IsIntegral S y) : y ∈ V := by
  let _ : Algebra S V := (Subring.inclusion hSV).toAlgebra
  have : IsScalarTower S V K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := K)).1 (hy.tower_top (A := V))
  rw [← hz]
  exact z.2

theorem det [Algebra.IsAlgebraic M K] (V V' : ValuationSubring K) (S : Subring K)
    (hS : ∀ y : M, algebraMap M K y ∈ V → algebraMap M K y ∈ S) (hSV' : S ≤ V'.toSubring)
    (hc : ∀ b, IsIntegral S b → (b ∈ V.nonunits ↔ b ∈ V'.nonunits)) : V ≤ V' := by
  intro x hx
  set v := V.valuation with hvdef
  set f := minpoly M x with hfdef
  have hf0 : f ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  set n := f.natDegree with hndef
  have hrel : ∑ i ∈ Finset.range (n + 1), algebraMap M K (f.coeff i) * x ^ i = 0 := by
    have := minpoly.aeval M x
    rw [Polynomial.aeval_eq_sum_range] at this
    simpa [Algebra.smul_def] using this
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1))
    (fun i => v (algebraMap M K (f.coeff i))) ⟨n, Finset.self_mem_range_succ n⟩
  set c := f.coeff i0 with hcdef
  have hvc : v (algebraMap M K c) ≠ 0 := by
    intro h0
    have := hmax n (Finset.self_mem_range_succ n)
    rw [h0, le_zero_iff, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap M K).injective] at this
    exact (Polynomial.leadingCoeff_ne_zero.2 hf0) this
  have hc0 : c ≠ 0 := fun h => hvc (by rw [h, map_zero, map_zero])
  have hle : ∀ i, v (algebraMap M K (f.coeff i)) ≤ v (algebraMap M K c) := by
    intro i
    by_cases hi : i < n + 1
    · exact hmax i (Finset.mem_range.2 hi)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, map_zero]
      exact zero_le
  have hb1 : ∀ i, v (algebraMap M K (f.coeff i / c)) ≤ 1 := by
    intro i
    rw [map_div₀, map_div₀]
    exact div_le_one_of_le₀ (hle i) zero_le
  have hbS : ∀ i, algebraMap M K (f.coeff i / c) ∈ S :=
    fun i => hS _ ((V.valuation_le_one_iff _).1 (hb1 i))
  let a : ℕ → S := fun i => ⟨algebraMap M K (f.coeff i / c), hbS i⟩
  have ha : ∀ i, algebraMap S K (a i) = algebraMap M K (f.coeff i / c) := fun i => rfl
  have hrel' : ∑ i ∈ Finset.range (n + 1), algebraMap S K (a i) * x ^ i = 0 := by
    have hh : ∀ i, algebraMap S K (a i) * x ^ i =
        (algebraMap M K c)⁻¹ * (algebraMap M K (f.coeff i) * x ^ i) := fun i => by
      rw [ha, map_div₀]; ring
    simp_rw [hh]
    rw [← Finset.mul_sum, hrel, mul_zero]
  set T := (Finset.range (n + 1)).filter (fun i => v (algebraMap S K (a i)) = 1) with hTdef
  have hi0T : i0 ∈ T := by
    rw [Finset.mem_filter]
    refine ⟨hi0, ?_⟩
    rw [ha, ← hcdef, div_self hc0, map_one, map_one]
  set r := T.max' ⟨i0, hi0T⟩ with hrdef
  have hrT : r ∈ T := T.max'_mem _
  have hrn : r ≤ n := by
    have := (Finset.mem_filter.1 hrT).1
    rw [Finset.mem_range] at this
    omega
  have hvr : v (algebraMap S K (a r)) = 1 := (Finset.mem_filter.1 hrT).2
  have hlt : ∀ i, r < i → i ≤ n → v (algebraMap S K (a i)) < 1 := by
    intro i hri hin
    refine lt_of_le_of_ne (by rw [ha]; exact hb1 i) fun h => ?_
    have hiT : i ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩
    have := T.le_max' i hiT
    omega
  have hvx : v x ≤ 1 := (V.valuation_le_one_iff x).2 hx
  have htl : v (tail a x r n) < 1 := by
    unfold tail
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    have := Finset.mem_Ico.1 hi
    rw [map_mul, map_pow]
    calc v (algebraMap S K (a i)) * v x ^ (i - r) ≤ v (algebraMap S K (a i)) * 1 :=
          mul_le_mul' le_rfl (pow_le_one' hvx _)
      _ = v (algebraMap S K (a i)) := mul_one _
      _ < 1 := hlt i (by omega) (by omega)
  have hs0 : v (algebraMap S K (a r) + tail a x r n) = 1 := by
    rw [add_comm, Valuation.map_add_eq_of_lt_right _ (by rw [hvr]; exact htl), hvr]
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have : algebraMap S K (a r) + tail a x r n =
        ∑ i ∈ Finset.range (n + 1), algebraMap S K (a i) * x ^ i := by
      rw [← Finset.sum_range_add_sum_Ico _ (show 1 ≤ n + 1 by omega), hr0]
      simp [tail]
    rw [this, hrel', map_zero] at hs0
    exact zero_ne_one hs0
  have hs1 : tail a x (r - 1) n = x * (algebraMap S K (a r) + tail a x r n) := by
    rw [tail_succ a x (show r - 1 + 1 ≤ n by omega), show r - 1 + 1 = r by omega]
    ring
  have hint0 : IsIntegral S (algebraMap S K (a r) + tail a x r n) := by
    refine isIntegral_algebraMap.add ?_
    rcases lt_or_eq_of_le hrn with h | h
    · exact tail_integral a x h hrel'
    · have : tail a x r n = 0 := by
        unfold tail
        rw [h, Finset.Ico_self, Finset.sum_empty]
      rw [this]
      exact isIntegral_zero
  have hint1 : IsIntegral S (tail a x (r - 1) n) := tail_integral a x (by omega) hrel'
  have h0' : algebraMap S K (a r) + tail a x r n ∉ V'.nonunits := by
    rw [← hc _ hint0, ValuationSubring.mem_nonunits_iff, ← hvdef, hs0]
    exact lt_irrefl 1
  have hs0' : V'.valuation (algebraMap S K (a r) + tail a x r n) = 1 := by
    rw [ValuationSubring.mem_nonunits_iff, not_lt] at h0'
    exact le_antisymm ((V'.valuation_le_one_iff _).2 (mem_of_int S V' hSV' hint0)) h0'
  have h1' := (V'.valuation_le_one_iff _).2 (mem_of_int S V' hSV' hint1)
  rw [hs1, map_mul, hs0', mul_one] at h1'
  exact (V'.valuation_le_one_iff x).1 h1'

end ValConjDet
end PadicSections.G
