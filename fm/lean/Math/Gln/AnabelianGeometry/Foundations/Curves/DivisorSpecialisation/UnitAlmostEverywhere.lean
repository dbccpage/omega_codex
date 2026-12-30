import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialisation.Statement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem valuation_root_le_one_of_monic {K : Type} [Field K] (V : ValuationSubring K) (p : Polynomial K) (hm : p.Monic)
    (hc : ∀ i, V.valuation (p.coeff i) ≤ 1) (x : K) (hx : p.eval x = 0) : V.valuation x ≤ 1 := by
  by_contra hf
  push Not at hf
  by_cases hn : p.natDegree = 0
  · rw [hm.natDegree_eq_zero] at hn
    simp [hn] at hx
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul,
    add_eq_zero_iff_eq_neg] at hx
  apply_fun V.valuation at hx
  rw [Valuation.map_neg, Valuation.map_pow] at hx
  have hg : V.valuation x ^ p.natDegree ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))
  refine ne_of_lt (V.valuation.map_sum_lt hg ?_) hx
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Valuation.map_mul, Valuation.map_pow]
  exact mul_lt_of_le_one_of_lt (hc i) (pow_lt_pow_right₀ hf hi)

theorem not_valuation_root_lt_one_of_coeff_zero_unit {K : Type} [Field K] (V : ValuationSubring K) (p : Polynomial K)
    (hc : ∀ i, V.valuation (p.coeff i) ≤ 1) (h0 : V.valuation (p.coeff 0) = 1) (x : K) (hx : p.eval x = 0) :
    ¬ V.valuation x < 1 := by
  intro hf
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, add_comm,
    add_eq_zero_iff_eq_neg] at hx
  apply_fun V.valuation at hx
  rw [Valuation.map_neg, h0] at hx
  refine ne_of_lt (V.valuation.map_sum_lt one_ne_zero ?_) hx.symm
  intro i _
  rw [Valuation.map_mul, Valuation.map_pow]
  exact mul_lt_of_le_one_of_lt (hc _) (pow_lt_one₀ zero_le hf (Nat.succ_ne_zero i))

theorem valuation_map_eq_one_of_comap_eq₂ {L' K : Type} [Field L'] [Field K] (ι : L' →+* K) (V : ValuationSubring K)
    (U : ValuationSubring L') (hVU : V.comap ι = U) {y : L'} (hy : U.valuation y = 1) : V.valuation (ι y) = 1 := by
  have hy0 : y ≠ 0 := by intro h; rw [h, Valuation.map_zero] at hy; exact zero_ne_one hy
  have h1 : y ∈ U := (U.valuation_le_one_iff _).1 (le_of_eq hy)
  have h2 : y⁻¹ ∈ U := (U.valuation_le_one_iff _).1 (by rw [map_inv₀, hy, inv_one])
  have h1' : ι y ∈ V := by have : y ∈ V.comap ι := hVU ▸ h1; exact this
  have h2' : ι y⁻¹ ∈ V := by have : y⁻¹ ∈ V.comap ι := hVU ▸ h2; exact this
  have hne : ι y ≠ 0 := (map_ne_zero ι).2 hy0
  have hpos : 0 < V.valuation (ι y) := by
    rw [zero_lt_iff]; intro h; exact hne ((Valuation.zero_iff _).1 h)
  refine le_antisymm ((V.valuation_le_one_iff _).2 h1') ?_
  have h3 := (V.valuation_le_one_iff _).2 h2'
  rw [map_inv₀, map_inv₀] at h3
  exact (inv_le_one₀ hpos).1 h3

theorem eventually_cofinite_valuation_eq_one {k L' : Type} [Field k] [IsAlgClosed k] [Field L'] [Algebra k L'] (hL : IsFunField k L')
    {a : L'} (ha : a ≠ 0) : ∀ᶠ U : HPlace k L' in Filter.cofinite, U.1.valuation a = 1 := by
  obtain ⟨-, hu, hdiv, -⟩ := PadicSections.V.CBaseT_base k L' hL
  obtain ⟨D, hD⟩ := hdiv a ha
  rw [Filter.eventually_cofinite]
  refine D.support.finite_toSet.subset fun U hU => ?_
  simp only [Set.mem_setOf_eq] at hU
  obtain ⟨t, ht⟩ := hu U
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  apply hU
  rw [hD U t ht, h0, zpow_zero]

theorem eventually_cofinite_valuation_root_eq_one {k L' K : Type} [Field k] [IsAlgClosed k] [Field L'] [Field K] [Algebra k L'] (hL : IsFunField k L')
    (ι : L' →+* K) {x : K} (hx0 : x ≠ 0) {p : Polynomial L'} (hp : p ≠ 0) (hpx : p.eval₂ ι x = 0) :
    ∀ᶠ U : HPlace k L' in Filter.cofinite, ∀ V : ValuationSubring K, V.comap ι = U.1 → V.valuation x = 1 := by
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  have hq0 : q.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; intro h; exact hnd (Polynomial.dvd_iff_isRoot.2 h)
  have hqne : q ≠ 0 := by intro h; rw [h] at hq0; simp at hq0
  have hqx : q.eval₂ ι x = 0 := by
    rw [hq, Polynomial.eval₂_mul, Polynomial.eval₂_pow] at hpx
    simp only [map_zero, Polynomial.C_0, sub_zero, Polynomial.eval₂_X] at hpx
    exact (mul_eq_zero.1 hpx).resolve_left (pow_ne_zero _ hx0)
  have hev : ∀ᶠ U : HPlace k L' in Filter.cofinite, ∀ i ∈ q.support, U.1.valuation (q.coeff i) = 1 :=
    (Filter.eventually_all_finset _).2 fun i hi => eventually_cofinite_valuation_eq_one hL (Polynomial.mem_support_iff.1 hi)
  refine hev.mono fun U hU V hVU => ?_
  have hc : ∀ i, V.valuation (ι (q.coeff i)) ≤ 1 := fun i => by
    by_cases hi : i ∈ q.support
    · exact le_of_eq (valuation_map_eq_one_of_comap_eq₂ ι V U.1 hVU (hU i hi))
    · rw [Polynomial.notMem_support_iff.1 hi, map_zero, Valuation.map_zero]; exact zero_le
  have hlc : V.valuation (ι q.leadingCoeff) = 1 :=
    valuation_map_eq_one_of_comap_eq₂ ι V U.1 hVU (hU _ (Polynomial.natDegree_mem_support_of_nonzero hqne))
  have hlc0 : ι q.leadingCoeff ≠ 0 := (map_ne_zero ι).2 (Polynomial.leadingCoeff_ne_zero.2 hqne)
  have hmon : (Polynomial.C (ι q.leadingCoeff)⁻¹ * q.map ι).Monic := by
    apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [Polynomial.leadingCoeff_map]; exact inv_mul_cancel₀ hlc0
  have hle := valuation_root_le_one_of_monic V _ hmon (fun i => by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Valuation.map_mul, map_inv₀, hlc, inv_one, one_mul]
      exact hc i) x (by rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, hqx, mul_zero])
  have hge := not_valuation_root_lt_one_of_coeff_zero_unit V (q.map ι) (fun i => by rw [Polynomial.coeff_map]; exact hc i)
    (by rw [Polynomial.coeff_map]; exact valuation_map_eq_one_of_comap_eq₂ ι V U.1 hVU (hU 0 (Polynomial.mem_support_iff.2 hq0)))
    x (by rw [Polynomial.eval_map, hqx])
  exact le_antisymm hle (not_lt.1 hge)
end PadicSections.G.LocalCurveModels
