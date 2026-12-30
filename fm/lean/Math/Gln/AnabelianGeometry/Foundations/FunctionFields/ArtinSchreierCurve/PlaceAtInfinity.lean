import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.MonomialBasis

namespace PadicSections
namespace H

open Polynomial PadicSections.B

variable {q : ℕ} {k : Type} [Field k] [IsDomain (ArtinSchreierRing q k)]

theorem artinSchreier_valuation_const_eq_one (V : HPlace k (ArtinSchreierFunctionField q k)) {c : k} (hc : c ≠ 0) :
    V.1.valuation (algebraMap k (ArtinSchreierFunctionField q k) c) = 1 := by
  apply le_antisymm ((V.1.valuation_le_one_iff _).2 (V.2.1 c))
  have h1 : V.1.valuation (algebraMap k (ArtinSchreierFunctionField q k) c⁻¹) ≤ 1 :=
    (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have h2 : V.1.valuation (algebraMap k (ArtinSchreierFunctionField q k) c) *
      V.1.valuation (algebraMap k (ArtinSchreierFunctionField q k) c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  calc (1 : V.1.ValueGroup) = _ := h2.symm
    _ ≤ V.1.valuation (algebraMap k (ArtinSchreierFunctionField q k) c) * 1 := mul_le_mul_of_nonneg_left h1 zero_le
    _ = _ := mul_one _

theorem artinSchreierRoot_mem_of_baseCoord_mem (hq : 2 ≤ q) (V : HPlace k (ArtinSchreierFunctionField q k)) (hV : ArtinSchreierBaseCoord q k ∈ V.1) :
    ArtinSchreierRoot q k ∈ V.1 := by
  by_contra hs
  have h1 : 1 < V.1.valuation (ArtinSchreierRoot q k) := by
    rw [← not_le, V.1.valuation_le_one_iff]; exact hs
  have h2 : V.1.valuation (ArtinSchreierRoot q k) < V.1.valuation (ArtinSchreierRoot q k ^ q) := by
    rw [map_pow V.1.valuation]
    calc _ = V.1.valuation (ArtinSchreierRoot q k) ^ 1 := (pow_one _).symm
      _ < _ := pow_lt_pow_right₀ h1 (by omega)
  have h3 := Valuation.map_sub_eq_of_lt_left V.1.valuation h2
  rw [artinSchreierRoot_pow_sub_self] at h3
  have h4 : V.1.valuation (ArtinSchreierBaseCoord q k ^ 2) ≤ 1 := (V.1.valuation_le_one_iff _).2 (pow_mem hV 2)
  rw [h3] at h4
  exact lt_irrefl _ ((h1.trans h2).trans_le h4)

theorem algebraMap_artinSchreierRing_eq_sum_monomials (hq : 2 ≤ q) (r : ArtinSchreierRing q k) :
    algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k) r =
      ∑ x ∈ ((ArtinSchreierMonomialBasis q k hq).repr r).support,
        algebraMap k (ArtinSchreierFunctionField q k) ((ArtinSchreierMonomialBasis q k hq).repr r x) *
          (ArtinSchreierBaseCoord q k ^ x.1 * ArtinSchreierRoot q k ^ (x.2 : ℕ)) := by
  conv_lhs => rw [← (ArtinSchreierMonomialBasis q k hq).linearCombination_repr r]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← IsScalarTower.toAlgHom_apply k, map_smul, IsScalarTower.toAlgHom_apply, Algebra.smul_def]
  obtain ⟨i, j⟩ := x
  rw [algebraMap_artinSchreierMonomialBasis]

theorem artinSchreierRing_mem_of_baseCoord_mem (hq : 2 ≤ q) (V : HPlace k (ArtinSchreierFunctionField q k)) (hV : ArtinSchreierBaseCoord q k ∈ V.1)
    (r : ArtinSchreierRing q k) : algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k) r ∈ V.1 := by
  rw [algebraMap_artinSchreierRing_eq_sum_monomials hq r]
  refine sum_mem fun x _ => mul_mem (V.2.1 _) (mul_mem (pow_mem hV _) ?_)
  exact pow_mem (artinSchreierRoot_mem_of_baseCoord_mem hq V hV) _

theorem artinSchreier_valuations_of_baseCoord_notMem (hq : 2 ≤ q) (V : HPlace k (ArtinSchreierFunctionField q k)) (hV : ArtinSchreierBaseCoord q k ∉ V.1) :
    1 < V.1.valuation (ArtinSchreierBaseCoord q k) ∧ 1 < V.1.valuation (ArtinSchreierRoot q k) ∧
      V.1.valuation (ArtinSchreierRoot q k) ^ q = V.1.valuation (ArtinSchreierBaseCoord q k) ^ 2 := by
  have ht : 1 < V.1.valuation (ArtinSchreierBaseCoord q k) := by
    rw [← not_le, V.1.valuation_le_one_iff]; exact hV
  have hs : 1 < V.1.valuation (ArtinSchreierRoot q k) := by
    by_contra hs
    rw [not_lt] at hs
    have hsv : ArtinSchreierRoot q k ∈ V.1 := (V.1.valuation_le_one_iff _).1 hs
    have h5 : ArtinSchreierBaseCoord q k ^ 2 ∈ V.1 := by
      rw [← artinSchreierRoot_pow_sub_self]; exact sub_mem (pow_mem hsv q) hsv
    have h6 := (V.1.valuation_le_one_iff _).2 h5
    rw [map_pow V.1.valuation] at h6
    have h7 := pow_lt_pow_right₀ ht (show 0 < 2 by norm_num)
    rw [pow_zero] at h7
    exact lt_irrefl _ (h7.trans_le h6)
  refine ⟨ht, hs, ?_⟩
  have h2 : V.1.valuation (ArtinSchreierRoot q k) < V.1.valuation (ArtinSchreierRoot q k ^ q) := by
    rw [map_pow V.1.valuation]
    calc _ = V.1.valuation (ArtinSchreierRoot q k) ^ 1 := (pow_one _).symm
      _ < _ := pow_lt_pow_right₀ hs (by omega)
  have h3 := Valuation.map_sub_eq_of_lt_left V.1.valuation h2
  rw [artinSchreierRoot_pow_sub_self, map_pow V.1.valuation, map_pow V.1.valuation] at h3
  exact h3.symm

theorem sq_and_odd_pow_of_odd_pow_eq_sq {G : Type} [CommGroupWithZero G] (a b : G) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ℕ) (hrel : a ^ (2 * h + 1) = b ^ 2) :
    (a ^ (h + 1) * b⁻¹) ^ 2 = a ∧ (a ^ (h + 1) * b⁻¹) ^ (2 * h + 1) = b := by
  constructor
  · rw [mul_pow, inv_pow, ← hrel, ← pow_mul, show (h + 1) * 2 = 2 * h + 1 + 1 by ring, pow_succ,
      mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]
  · rw [mul_pow, inv_pow, ← pow_mul, show (h + 1) * (2 * h + 1) = (2 * h + 1) * (h + 1) by ring,
      pow_mul, hrel, ← pow_mul, show 2 * (h + 1) = 2 * h + 1 + 1 by ring, pow_succ, mul_right_comm,
      mul_inv_cancel₀ (pow_ne_zero _ hb), one_mul]

noncomputable def ArtinSchreierPoleValue (V : HPlace k (ArtinSchreierFunctionField q k)) : V.1.ValueGroup :=
  V.1.valuation (ArtinSchreierRoot q k) ^ (q / 2 + 1) * (V.1.valuation (ArtinSchreierBaseCoord q k))⁻¹

theorem artinSchreierPoleValue_spec (hq : 2 ≤ q) (hodd : Odd q) (V : HPlace k (ArtinSchreierFunctionField q k))
    (hV : ArtinSchreierBaseCoord q k ∉ V.1) :
    ArtinSchreierPoleValue V ^ 2 = V.1.valuation (ArtinSchreierRoot q k) ∧
      ArtinSchreierPoleValue V ^ q = V.1.valuation (ArtinSchreierBaseCoord q k) ∧ 1 < ArtinSchreierPoleValue V := by
  obtain ⟨ht, hs, hrel⟩ := artinSchreier_valuations_of_baseCoord_notMem hq V hV
  have hq' : q = 2 * (q / 2) + 1 := by have := Nat.odd_iff.mp hodd; omega
  have hrel' : V.1.valuation (ArtinSchreierRoot q k) ^ (2 * (q / 2) + 1) = V.1.valuation (ArtinSchreierBaseCoord q k) ^ 2 :=
    (congrArg (fun n => V.1.valuation (ArtinSchreierRoot q k) ^ n) hq').symm.trans hrel
  obtain ⟨e2, eq⟩ := sq_and_odd_pow_of_odd_pow_eq_sq _ _ (ne_of_gt (zero_lt_one.trans hs))
    (ne_of_gt (zero_lt_one.trans ht)) (q / 2) hrel'
  have e2' : ArtinSchreierPoleValue V ^ 2 = V.1.valuation (ArtinSchreierRoot q k) := e2
  refine ⟨e2', ?_, ?_⟩
  · exact (congrArg (fun n => ArtinSchreierPoleValue V ^ n) hq').trans eq
  · by_contra hg
    rw [not_lt] at hg
    have := pow_le_one' hg 2
    rw [e2'] at this
    exact lt_irrefl _ (hs.trans_le this)

theorem artinSchreier_valuation_monomial (hq : 2 ≤ q) (hodd : Odd q) (V : HPlace k (ArtinSchreierFunctionField q k))
    (hV : ArtinSchreierBaseCoord q k ∉ V.1) (i j : ℕ) :
    V.1.valuation (ArtinSchreierBaseCoord q k ^ i * ArtinSchreierRoot q k ^ j) = ArtinSchreierPoleValue V ^ (q * i + 2 * j) := by
  obtain ⟨h2, hqq, -⟩ := artinSchreierPoleValue_spec hq hodd V hV
  rw [map_mul, map_pow V.1.valuation, map_pow V.1.valuation, ← h2, ← hqq, ← pow_mul, ← pow_mul,
    ← pow_add]

theorem mul_add_two_mul_injective_of_odd (hodd : Odd q) {x y : ℕ × Fin q}
    (h : q * x.1 + 2 * (x.2 : ℕ) = q * y.1 + 2 * (y.2 : ℕ)) : x = y := by
  have hm : 2 * (x.2 : ℕ) ≡ 2 * (y.2 : ℕ) [MOD q] := by
    unfold Nat.ModEq
    have := congrArg (· % q) h
    simpa [Nat.mul_add_mod_self_left] using this
  have hc : q.gcd 2 = 1 := by
    have h1 := Nat.odd_iff.mp hodd
    rw [Nat.gcd_comm, Nat.gcd_rec, h1]
    rfl
  have hj := (Nat.ModEq.cancel_left_of_coprime hc hm).eq_of_lt_of_lt x.2.isLt y.2.isLt
  have hi : x.1 = y.1 := by
    have hq0 : 0 < q := hodd.pos
    rw [hj] at h
    exact Nat.eq_of_mul_eq_mul_left hq0 (by omega)
  exact Prod.ext hi (Fin.ext hj)

noncomputable def ArtinSchreierWeightedDegree (hq : 2 ≤ q) (r : ArtinSchreierRing q k) : ℕ :=
  ((ArtinSchreierMonomialBasis q k hq).repr r).support.sup fun x => q * x.1 + 2 * (x.2 : ℕ)

theorem valuation_eq_poleValue_pow_weightedDegree (hq : 2 ≤ q) (hodd : Odd q) (V : HPlace k (ArtinSchreierFunctionField q k))
    (hV : ArtinSchreierBaseCoord q k ∉ V.1) (r : ArtinSchreierRing q k) (hr : r ≠ 0) :
    V.1.valuation (algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k) r) =
      ArtinSchreierPoleValue V ^ ArtinSchreierWeightedDegree hq r := by
  classical
  obtain ⟨-, -, hγ⟩ := artinSchreierPoleValue_spec hq hodd V hV
  have hγ0 : ArtinSchreierPoleValue V ≠ 0 := ne_of_gt (zero_lt_one.trans hγ)
  obtain ⟨c, hc⟩ : ∃ c, c = (ArtinSchreierMonomialBasis q k hq).repr r := ⟨_, rfl⟩
  have hne : c.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff, hc]; exact (LinearEquiv.map_ne_zero_iff _).2 hr
  obtain ⟨x0, hx0, hmax⟩ := c.support.exists_max_image (fun x => q * x.1 + 2 * (x.2 : ℕ)) hne
  have hE : ArtinSchreierWeightedDegree hq r = q * x0.1 + 2 * (x0.2 : ℕ) := by
    unfold ArtinSchreierWeightedDegree
    rw [← hc]
    exact le_antisymm (Finset.sup_le fun y hy => hmax y hy)
      (Finset.le_sup (f := fun x => q * x.1 + 2 * (x.2 : ℕ)) hx0)
  have hterm : ∀ x ∈ c.support, V.1.valuation (algebraMap k (ArtinSchreierFunctionField q k) (c x) *
      (ArtinSchreierBaseCoord q k ^ x.1 * ArtinSchreierRoot q k ^ (x.2 : ℕ))) = ArtinSchreierPoleValue V ^ (q * x.1 + 2 * (x.2 : ℕ)) := by
    intro x hx
    rw [map_mul, artinSchreier_valuation_const_eq_one V (Finsupp.mem_support_iff.1 hx), one_mul,
      artinSchreier_valuation_monomial hq hodd V hV]
  rw [algebraMap_artinSchreierRing_eq_sum_monomials hq r, ← hc, ← Finset.add_sum_erase _ _ hx0,
    Valuation.map_add_eq_of_lt_left, hterm x0 hx0, hE]
  rw [hterm x0 hx0]
  apply Valuation.map_sum_lt _ (pow_ne_zero _ hγ0)
  intro y hy
  rw [hterm y (Finset.mem_of_mem_erase hy)]
  apply pow_lt_pow_right₀ hγ
  exact lt_of_le_of_ne (hmax y (Finset.mem_of_mem_erase hy))
    (fun h => Finset.ne_of_mem_erase hy (mul_add_two_mul_injective_of_odd hodd h))

theorem div_mem_iff_artinSchreierWeightedDegree_le (hq : 2 ≤ q) (hodd : Odd q) (V : HPlace k (ArtinSchreierFunctionField q k))
    (hV : ArtinSchreierBaseCoord q k ∉ V.1) (a b : ArtinSchreierRing q k) (ha : a ≠ 0) (hb : b ≠ 0) :
    algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k) a / algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k) b ∈ V.1 ↔
      ArtinSchreierWeightedDegree hq a ≤ ArtinSchreierWeightedDegree hq b := by
  obtain ⟨-, -, hγ⟩ := artinSchreierPoleValue_spec hq hodd V hV
  have hγ0 : ArtinSchreierPoleValue V ≠ 0 := ne_of_gt (zero_lt_one.trans hγ)
  rw [← V.1.valuation_le_one_iff, map_div₀, valuation_eq_poleValue_pow_weightedDegree hq hodd V hV a ha,
    valuation_eq_poleValue_pow_weightedDegree hq hodd V hV b hb, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ hγ0)),
    pow_le_pow_iff_right₀ hγ]

theorem place_unique_of_artinSchreierBaseCoord_notMem (hq : 2 ≤ q) (hodd : Odd q) (V W : HPlace k (ArtinSchreierFunctionField q k))
    (hV : ArtinSchreierBaseCoord q k ∉ V.1) (hW : ArtinSchreierBaseCoord q k ∉ W.1) : V = W := by
  apply Subtype.ext
  apply ValuationSubring.ext
  intro x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := ArtinSchreierRing q k) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  by_cases ha : a = 0
  · subst ha
    simp only [map_zero, zero_div]
    exact ⟨fun _ => W.1.zero_mem, fun _ => V.1.zero_mem⟩
  · rw [div_mem_iff_artinSchreierWeightedDegree_le hq hodd V hV a b ha hb0, div_mem_iff_artinSchreierWeightedDegree_le hq hodd W hW a b ha hb0]

theorem exists_valuation_eq_artinSchreierPoleValue_zpow (hq : 2 ≤ q) (hodd : Odd q) (V : HPlace k (ArtinSchreierFunctionField q k))
    (hV : ArtinSchreierBaseCoord q k ∉ V.1) (x : ArtinSchreierFunctionField q k) (hx : x ≠ 0) :
    ∃ m : ℤ, V.1.valuation x = ArtinSchreierPoleValue V ^ m := by
  obtain ⟨-, -, hγ⟩ := artinSchreierPoleValue_spec hq hodd V hV
  have hγ0 : ArtinSchreierPoleValue V ≠ 0 := ne_of_gt (zero_lt_one.trans hγ)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := ArtinSchreierRing q k) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  refine ⟨(ArtinSchreierWeightedDegree hq a : ℤ) - ArtinSchreierWeightedDegree hq b, ?_⟩
  rw [map_div₀, valuation_eq_poleValue_pow_weightedDegree hq hodd V hV a ha, valuation_eq_poleValue_pow_weightedDegree hq hodd V hV b hb0,
    zpow_sub₀ hγ0, zpow_natCast, zpow_natCast]

theorem valuation_uniformizer_eq_poleValue_inv (hq : 2 ≤ q) (hodd : Odd q) (V : HPlace k (ArtinSchreierFunctionField q k))
    (hV : ArtinSchreierBaseCoord q k ∉ V.1) (t : ArtinSchreierFunctionField q k) (ht : IsUnif V t) :
    V.1.valuation t = (ArtinSchreierPoleValue V)⁻¹ := by
  obtain ⟨-, -, hγ⟩ := artinSchreierPoleValue_spec hq hodd V hV
  have hγ0 : ArtinSchreierPoleValue V ≠ 0 := ne_of_gt (zero_lt_one.trans hγ)
  have hy : V.1.valuation (ArtinSchreierBaseCoord q k * (ArtinSchreierRoot q k ^ (q / 2 + 1))⁻¹) = (ArtinSchreierPoleValue V)⁻¹ := by
    rw [map_mul, map_inv₀, map_pow V.1.valuation, ArtinSchreierPoleValue, mul_inv, inv_inv, mul_comm]
  have hlt : (ArtinSchreierPoleValue V)⁻¹ < 1 := (inv_lt_one₀ (zero_lt_iff.2 hγ0)).2 hγ
  have h1 : (ArtinSchreierPoleValue V)⁻¹ ≤ V.1.valuation t := by
    rw [← hy]; exact ht.2 _ (by rw [hy]; exact hlt)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact inv_ne_zero hγ0 (le_antisymm h1 zero_le)
  obtain ⟨m, hm⟩ := exists_valuation_eq_artinSchreierPoleValue_zpow hq hodd V hV t ht0
  have h3 := ht.1
  rw [hm] at h1 h3 ⊢
  rw [← zpow_neg_one] at h1 ⊢
  have hm1 : m < 0 := by
    rw [← zpow_zero (ArtinSchreierPoleValue V)] at h3; exact (zpow_lt_zpow_iff_right₀ hγ).1 h3
  have hm2 : -1 ≤ m := (zpow_le_zpow_iff_right₀ hγ).1 h1
  rw [show m = -1 by omega]

theorem exists_place_artinSchreierBaseCoord_notMem (hq : 2 ≤ q) : ∃ V : HPlace k (ArtinSchreierFunctionField q k), ArtinSchreierBaseCoord q k ∉ V.1 := by
  have hx : ArtinSchreierBaseCoord q k ∉ (integralClosure k (ArtinSchreierFunctionField q k)).toSubring :=
    fun h => artinSchreierBaseCoord_not_isIntegral q k hq h
  obtain ⟨V, hRV, hV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx
  refine ⟨⟨V, fun c => hRV (isIntegral_algebraMap (R := k) (x := c)), ?_⟩, hV⟩
  rintro rfl
  exact hV (ValuationSubring.mem_top _)

noncomputable def ArtinSchreierPlaceAtInfinity (hq : 2 ≤ q) : HPlace k (ArtinSchreierFunctionField q k) :=
  (exists_place_artinSchreierBaseCoord_notMem (k := k) hq).choose

theorem artinSchreierPlaceAtInfinity_spec (hq : 2 ≤ q) : ArtinSchreierBaseCoord q k ∉ (ArtinSchreierPlaceAtInfinity (k := k) hq).1 :=
  (exists_place_artinSchreierBaseCoord_notMem (k := k) hq).choose_spec

end H
end PadicSections
