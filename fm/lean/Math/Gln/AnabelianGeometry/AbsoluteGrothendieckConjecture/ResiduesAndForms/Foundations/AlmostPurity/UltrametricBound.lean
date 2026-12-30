import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.UltrametricStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.IsobaricPolynomials

open MvPolynomial Filter Topology
open scoped NNReal ENNReal

namespace AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity

noncomputable def shiftedWittValuationTerm {L : Type*} [Field L] (p : ℕ) (v : Valuation L ℝ≥0) (n k : ℕ) (a : L) :
    ℝ≥0 :=
  ((p : ℝ≥0) ^ k)⁻¹ * v a ^ ((p : ℝ) ^ (-((k : ℝ) + n + 2)))

theorem key_bound {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    {K : ℕ} [NeZero K] (P : MvPolynomial (Fin K × ℕ) ℤ) (m n : ℕ)
    (hP : IsWeightedHomogeneous (isoWt p) P (p ^ m))
    (hvars : P.vars ⊆ Finset.univ ×ˢ Finset.range (m + 1)) (xs : Fin K → ℕ → L) :
    ∃ j : Fin K, ∃ i ≤ m, shiftedWittValuationTerm p v n m (aeval (Function.uncurry xs) P) ≤
      ((p : ℝ≥0) ^ (m - i))⁻¹ * shiftedWittValuationTerm p v n i (xs j i) := by
  classical
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  set S : Finset (Fin K × ℕ) := Finset.univ ×ˢ Finset.range (m + 1) with hSdef
  set F : Fin K × ℕ → ℝ≥0 := fun q => v (xs q.1 q.2) ^ (((p : ℝ) ^ q.2)⁻¹) with hF
  have hS : S.Nonempty := ⟨(0, 0), by simp [S]⟩
  obtain ⟨q, hqS, hqM⟩ := Finset.exists_mem_eq_sup S hS F
  have hroot : ∀ q : Fin K × ℕ, v (xs q.1 q.2) = F q ^ (p ^ q.2) := by
    intro q
    simp only [F]
    rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul]
    have : ((p : ℝ) ^ q.2)⁻¹ * ((p ^ q.2 : ℕ) : ℝ) = 1 := by
      push_cast; field_simp
    rw [this, NNReal.rpow_one]
  have hbound : v (aeval (Function.uncurry xs) P) ≤ (S.sup F) ^ (p ^ m) := by
    apply val_aeval_le v (isoWt p) P _ hP
    intro s hs
    show v (xs s.1 s.2) ≤ _
    rw [hroot s]
    exact pow_le_pow_left₀ (by positivity) (Finset.le_sup (hvars hs)) _
  have hqm : q.2 ≤ m := by
    have := (Finset.mem_product.1 hqS).2
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 this)
  refine ⟨q.1, q.2, hqm, ?_⟩
  set i := q.2
  set a := v (xs q.1 i)
  have hr : (0 : ℝ) ≤ (p : ℝ) ^ (-((m : ℝ) + n + 2)) := Real.rpow_nonneg hp0.le _
  have e1 : ((p ^ m : ℕ) : ℝ) * (p : ℝ) ^ (-((m : ℝ) + n + 2)) = (p : ℝ) ^ (-((n : ℝ) + 2)) := by
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_add hp0]
    congr 1; ring
  have e2 : ((p : ℝ) ^ i)⁻¹ * (p : ℝ) ^ (-((n : ℝ) + 2)) = (p : ℝ) ^ (-((i : ℝ) + n + 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hp0.le, ← Real.rpow_add hp0]
    congr 1; ring
  have hpm : ((p : ℝ≥0) ^ m)⁻¹ = ((p : ℝ≥0) ^ (m - i))⁻¹ * ((p : ℝ≥0) ^ i)⁻¹ := by
    rw [← mul_inv, ← pow_add, Nat.sub_add_cancel hqm]
  unfold shiftedWittValuationTerm
  calc ((p : ℝ≥0) ^ m)⁻¹ * v (aeval (Function.uncurry xs) P) ^ ((p : ℝ) ^ (-((m : ℝ) + n + 2)))
      ≤ ((p : ℝ≥0) ^ m)⁻¹ * ((S.sup F) ^ (p ^ m)) ^ ((p : ℝ) ^ (-((m : ℝ) + n + 2))) :=
        mul_le_mul_of_nonneg_left (NNReal.rpow_le_rpow hbound hr) (by positivity)
    _ = ((p : ℝ≥0) ^ m)⁻¹ * a ^ ((p : ℝ) ^ (-((i : ℝ) + n + 2))) := by
        rw [hqM, ← NNReal.rpow_natCast (F q) (p ^ m), ← NNReal.rpow_mul, e1]
        simp only [F]
        rw [← NNReal.rpow_mul, e2]
    _ = ((p : ℝ≥0) ^ (m - i))⁻¹ * (((p : ℝ≥0) ^ i)⁻¹ * a ^ ((p : ℝ) ^ (-((i : ℝ) + n + 2)))) := by
        rw [hpm, mul_assoc]

theorem shiftedWittValuationTerm_add {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    (n m : ℕ) (x y : WittVector p L) :
    ∃ i ≤ m, shiftedWittValuationTerm p v n m ((x + y).coeff m) ≤
      ((p : ℝ≥0) ^ (m - i))⁻¹ * max (shiftedWittValuationTerm p v n i (x.coeff i)) (shiftedWittValuationTerm p v n i (y.coeff i)) := by
  obtain ⟨j, i, hi, h⟩ := key_bound v (WittVector.wittAdd p m) m n (iso_add p m)
    (wittStructureInt_vars _ _ _) ![x.coeff, y.coeff]
  refine ⟨i, hi, ?_⟩
  rw [WittVector.add_coeff]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  fin_cases j
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem shiftedWittValuationTerm_neg {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    (n m : ℕ) (x : WittVector p L) :
    ∃ i ≤ m, shiftedWittValuationTerm p v n m ((-x).coeff m) ≤ ((p : ℝ≥0) ^ (m - i))⁻¹ * shiftedWittValuationTerm p v n i (x.coeff i) := by
  obtain ⟨j, i, hi, h⟩ := key_bound v (WittVector.wittNeg p m) m n (iso_neg p m)
    (wittStructureInt_vars _ _ _) ![x.coeff]
  refine ⟨i, hi, ?_⟩
  rw [WittVector.neg_coeff]
  fin_cases j
  exact h

theorem inv_pow_le_one' (p : ℕ) [Fact p.Prime] (k : ℕ) : ((p : ℝ≥0) ^ k)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))

theorem wAbs_add_le_max {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    (n : ℕ) (x y : WittVector p L) : wAbs v n (x + y) ≤ max (wAbs v n x) (wAbs v n y) := by
  unfold wAbs
  refine iSup_le fun m => ?_
  obtain ⟨i, -, h⟩ := shiftedWittValuationTerm_add v n m x y
  have h' : shiftedWittValuationTerm p v n m ((x + y).coeff m) ≤
      max (shiftedWittValuationTerm p v n i (x.coeff i)) (shiftedWittValuationTerm p v n i (y.coeff i)) :=
    h.trans ((mul_le_mul_of_nonneg_right (inv_pow_le_one' p _) (by positivity)).trans
      (le_of_eq (one_mul _)))
  have hx := le_iSup (fun k : ℕ => ((shiftedWittValuationTerm p v n k (x.coeff k) : ℝ≥0) : ℝ≥0∞)) i
  have hy := le_iSup (fun k : ℕ => ((shiftedWittValuationTerm p v n k (y.coeff k) : ℝ≥0) : ℝ≥0∞)) i
  calc ((shiftedWittValuationTerm p v n m ((x + y).coeff m) : ℝ≥0) : ℝ≥0∞)
      ≤ ((max (shiftedWittValuationTerm p v n i (x.coeff i)) (shiftedWittValuationTerm p v n i (y.coeff i)) : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_le_coe.2 h'
    _ = max ((shiftedWittValuationTerm p v n i (x.coeff i) : ℝ≥0) : ℝ≥0∞) ((shiftedWittValuationTerm p v n i (y.coeff i) : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_max _ _
    _ ≤ _ := max_le_max hx hy

theorem wAbs_neg_le_wAbs {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    (n : ℕ) (x : WittVector p L) : wAbs v n (-x) ≤ wAbs v n x := by
  unfold wAbs
  refine iSup_le fun m => ?_
  obtain ⟨i, -, h⟩ := shiftedWittValuationTerm_neg v n m x
  have h' : shiftedWittValuationTerm p v n m ((-x).coeff m) ≤ shiftedWittValuationTerm p v n i (x.coeff i) :=
    h.trans ((mul_le_mul_of_nonneg_right (inv_pow_le_one' p _) (by positivity)).trans
      (le_of_eq (one_mul _)))
  exact (ENNReal.coe_le_coe.2 h').trans
    (le_iSup (fun k : ℕ => ((shiftedWittValuationTerm p v n k (x.coeff k) : ℝ≥0) : ℝ≥0∞)) i)

theorem tendsto_of_shift_bound (p : ℕ) [Fact p.Prime] (s t : ℕ → ℝ≥0)
    (hs : Tendsto s atTop (𝓝 0))
    (ht : ∀ m, ∃ i ≤ m, t m ≤ ((p : ℝ≥0) ^ (m - i))⁻¹ * s i) : Tendsto t atTop (𝓝 0) := by
  have hp1 : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [tendsto_order]
  refine ⟨fun a ha => absurd ha (not_lt_of_ge (by positivity)), fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hs).2 ε hε)
  set B := (Finset.range N).sup s
  have hq : Tendsto (fun k : ℕ => ((p : ℝ≥0)⁻¹) ^ k * B) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hp1)).mul_const B
    simpa using this
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 hq).2 ε hε)
  refine eventually_atTop.2 ⟨N + K, fun m hm => ?_⟩
  obtain ⟨i, hi, hti⟩ := ht m
  by_cases hiN : N ≤ i
  · calc t m ≤ ((p : ℝ≥0) ^ (m - i))⁻¹ * s i := hti
      _ ≤ 1 * s i := mul_le_mul_of_nonneg_right (inv_pow_le_one' p _) (by positivity)
      _ = s i := one_mul _
      _ < ε := hN i hiN
  · push Not at hiN
    have hsi : s i ≤ B := Finset.le_sup (Finset.mem_range.2 hiN)
    have hpow : ((p : ℝ≥0) ^ (m - i))⁻¹ ≤ ((p : ℝ≥0)⁻¹) ^ K := by
      rw [← inv_pow]
      apply pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp1.le)
      omega
    calc t m ≤ ((p : ℝ≥0) ^ (m - i))⁻¹ * s i := hti
      _ ≤ ((p : ℝ≥0)⁻¹) ^ K * B := mul_le_mul' hpow hsi
      _ < ε := hK K le_rfl

theorem wittCoeffValuationTerm_eq_shiftedWittValuationTerm {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    (x : WittVector p L) (k : ℕ) : wittCoeffValuationTerm v x k = shiftedWittValuationTerm p v 0 k (x.coeff k) := by
  simp [wittCoeffValuationTerm, shiftedWittValuationTerm]

theorem add_mem_boundedWitt {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    {x y : WittVector p L} (hx : x ∈ AA v) (hy : y ∈ AA v) : x + y ∈ AA v := by
  have hs : Tendsto (fun i => max (wittCoeffValuationTerm v x i) (wittCoeffValuationTerm v y i)) atTop (𝓝 0) := by
    simpa using (hx.max hy : Tendsto _ atTop (𝓝 (max (0 : ℝ≥0) 0)))
  apply tendsto_of_shift_bound p _ _ hs
  intro m
  obtain ⟨i, hi, h⟩ := shiftedWittValuationTerm_add v 0 m x y
  exact ⟨i, hi, by simpa only [wittCoeffValuationTerm_eq_shiftedWittValuationTerm] using h⟩

theorem neg_mem_boundedWitt {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    {x : WittVector p L} (hx : x ∈ AA v) : -x ∈ AA v := by
  apply tendsto_of_shift_bound p _ _ hx
  intro m
  obtain ⟨i, hi, h⟩ := shiftedWittValuationTerm_neg v 0 m x
  exact ⟨i, hi, by simpa only [wittCoeffValuationTerm_eq_shiftedWittValuationTerm] using h⟩

theorem zero_mem_boundedWitt {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0) :
    (0 : WittVector p L) ∈ AA v := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h : wittCoeffValuationTerm v (0 : WittVector p L) = fun _ => 0 := by
    funext k
    simp only [wittCoeffValuationTerm, WittVector.zero_coeff, map_zero]
    rw [NNReal.zero_rpow (Real.rpow_pos_of_pos hp0 _).ne', mul_zero]
  show Tendsto (wittCoeffValuationTerm v (0 : WittVector p L)) atTop (𝓝 0)
  rw [h]; exact tendsto_const_nhds

theorem one_mem_boundedWitt {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0) :
    (1 : WittVector p L) ∈ AA v := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  show Tendsto (wittCoeffValuationTerm v (1 : WittVector p L)) atTop (𝓝 0)
  apply tendsto_const_nhds.congr'
  refine eventually_atTop.2 ⟨1, fun k hk => ?_⟩
  simp only [wittCoeffValuationTerm]
  rw [WittVector.one_coeff_eq_of_pos p L k (by omega), map_zero,
    NNReal.zero_rpow (Real.rpow_pos_of_pos hp0 _).ne', mul_zero]

end AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity
