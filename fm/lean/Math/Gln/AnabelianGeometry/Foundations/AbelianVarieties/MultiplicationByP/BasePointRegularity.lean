import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.Cofactors
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.ThetaQuotientBasePoint

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_thetaQuotient_at_basePoint (hNt : ThetaQuotientsWithBasePoint) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (n N m P : ℕ)
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hN : N = m ^ 2 * n) (hP : 2 * P = m * n * (m - 1))
    (hP2 : 2 ≤ P) (B' : Fin n → T.M) (Bb : Fin N → T.M) (Z : T.M) (hB' : ∀ i, T.IsFixedOverSubfield L (B' i))
    (hBb : ∀ j, T.IsFixedOverSubfield L (Bb j)) (hZ : T.IsFixedOverSubfield L Z) (hs : m • ∑ i, B' i = ∑ j, Bb j) (X₀ : T.M)
    (hX₀ : T.IsFixedOverSubfield L X₀) (hX₀a : ∀ i, T.ϑ (m • X₀ + B' i) ≠ 0) (hX₀b : ∀ j, T.ϑ (X₀ + Bb j) ≠ 0)
    (hX₀z : T.ϑ (X₀ + Z) ≠ 0) :
    ∃ κ : ℤˣ, ∃ W : T.M → Ω,
      (∀ X, T.ϑ (X + Z) ≠ 0 → W X = ((κ : ℤ) : Ω) * (T.ThetaTranslateProduct B' (m • X) / T.ThetaTranslateProduct Bb X)) ∧
      T.IsRationalPeriodicFunction L (fun X => T.ThetaTranslateProduct Bb X * T.ϑ (X + Z)) W := by
  obtain ⟨ε, hε⟩ := hT.o3
  have he : ((ε : ℤ) : Ω) ≠ 0 := by
    rcases Int.units_eq_one_or ε with h1 | h1 <;> simp [h1]
  have hNz : (N : ℤ) = (m : ℤ) ^ 2 * n := by rw [hN]; push_cast; ring
  have hPz : 2 * (P : ℤ) = (m : ℤ) * n * ((m : ℤ) - 1) := by
    have := congrArg (Nat.cast (R := ℤ)) hP
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at this
    exact this
  have hk := integerVectors_injective n N m (by exact_mod_cast hm) hn
  have hc : ∀ t, BlockCoefficientFunction n N P t ≠ 0 := by
    intro t
    rcases t with i | j | t
    · simp [BlockCoefficientFunction]
    · simp [BlockCoefficientFunction]
    · fin_cases t <;> simp [BlockCoefficientFunction] <;> omega
  set C := CofactorList T n N B' Bb Z with hC
  set ν : (Fin (n + N + 1 + 1) → ℤ) →₀ ℤ :=
    ∑ t, Finsupp.single (KeyIntegerVector n N m t) (BlockCoefficientFunction n N P t) with hν
  have hFx : ∀ j, T.IsFixedOverSubfield L (C j) := by
    intro j
    refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) j1
      · rw [hC]; unfold CofactorList; simp only [Fin.append_left]; exact hB' a
      · rw [hC]; unfold CofactorList; simp only [Fin.append_left, Fin.append_right]; exact hBb b
    · rw [hC]; unfold CofactorList; simp only [Fin.append_right]
      have : j2 = 0 := Subsingleton.elim _ _
      subst this; simpa using hZ
  have hsupp : ∃ X₀, T.IsFixedOverSubfield L X₀ ∧ ∀ v ∈ ν.support, T.ϑ (T.intLinearCombination v (Fin.cons X₀ C)) ≠ 0 := by
    refine ⟨X₀, hX₀, fun v hv => ?_⟩
    rw [hν, integerVector_support _ hk _ hc] at hv
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hv
    obtain ⟨t, rfl⟩ := hv
    obtain ⟨vA, vB, v0, v1, v2⟩ := intLinearCombination_cofactorList T n N B' Bb Z m hs X₀
    simp only [← hC] at vA vB v0 v1 v2
    rcases t with i | j | t
    · rw [vA]; exact hX₀a i
    · rw [vB]; exact hX₀b j
    · fin_cases t
      · have h0 : T.ϑ (T.intLinearCombination (KeyIntegerVector n N m (Sum.inr (Sum.inr 0))) (Fin.cons X₀ C)) ≠ 0 := by
          rw [v0]; exact hX₀z
        exact h0
      · have h0 : T.ϑ (T.intLinearCombination (KeyIntegerVector n N m (Sum.inr (Sum.inr 1))) (Fin.cons X₀ C)) ≠ 0 := by
          rw [v1, hε]; exact mul_ne_zero he hX₀z
        exact h0
      · have h0 : T.ϑ (T.intLinearCombination (KeyIntegerVector n N m (Sum.inr (Sum.inr 2))) (Fin.cons X₀ C)) ≠ 0 := by
          rw [v2, hε]; exact mul_ne_zero he hX₀z
        exact h0
  have h1 : (ν.sum fun v n => n * v 0) = 0 :=
    (integerVector_sum _ _ (fun v : Fin (n + N + 1 + 1) → ℤ => v 0)).trans (sum_coeff_mul_exponentVector_zero n N m P hNz hPz)
  have h2 : (ν.sum fun v n => n * v 0 ^ 2) = 0 :=
    (integerVector_sum _ _ (fun v : Fin (n + N + 1 + 1) → ℤ => v 0 ^ 2)).trans (sum_coeff_mul_exponentVector_zero_sq n N m P hNz)
  have h3 : ∀ j : Fin (n + N + 1), (ν.sum fun v n => n * (v 0 * v j.succ)) = 0 := fun j =>
    (integerVector_sum _ _ (fun v : Fin (n + N + 1 + 1) → ℤ => v 0 * v j.succ)).trans (sum_coeff_mul_exponentVector_cross n N m P j)
  have hR := hNt p K k Ω hp hU h T hT L hL (n + N + 1) C ν hFx hsupp h1 h2 h3
  have hκ : ((ε : ℤ) : Ω) ^ (-(P : ℤ)) = (((ε ^ P : ℤˣ) : ℤ) : Ω) := by
    rcases Int.units_eq_one_or ε with h1 | h1
    · subst h1; simp
    · subst h1
      rcases Nat.even_or_odd P with hE | hO
      · simp [hE.neg_one_pow, zpow_neg, zpow_natCast]
      · simp [hO.neg_one_pow, zpow_neg, zpow_natCast]
  refine ⟨ε ^ P, _, ?_, regularOn_of_ne_zero_imp T L _ _ _ hR ?_⟩
  · intro X hX
    obtain ⟨vA, vB, v0, v1, v2⟩ := intLinearCombination_cofactorList T n N B' Bb Z m hs X
    simp only [← hC] at vA vB v0 v1 v2
    rw [hν, prod_sum_single_of_injective _ hk _ hc]
    simp only [Fintype.prod_sum_type, Fin.prod_univ_three, BlockCoefficientFunction, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [v0, v1, v2]
    simp only [vA, vB, zpow_one, zpow_neg_one, Finset.prod_inv_distrib]
    rw [hε (X + Z)]
    have hth := mul_ne_zero he hX
    have key : T.ϑ (X + Z) ^ (P : ℤ) * (((ε : ℤ) : Ω) * T.ϑ (X + Z)) ^ (-((P : ℤ) - 1)) *
        (((ε : ℤ) : Ω) * T.ϑ (X + Z))⁻¹ = ((ε : ℤ) : Ω) ^ (-(P : ℤ)) := by
      rw [mul_assoc, ← zpow_neg_one, ← zpow_add₀ hth, show -((P : ℤ) - 1) + -1 = -(P : ℤ) by ring, mul_zpow,
        zpow_neg (T.ϑ (X + Z)), ← mul_assoc, mul_comm (T.ϑ (X + Z) ^ (P : ℤ)), mul_assoc,
        mul_inv_cancel₀ (zpow_ne_zero _ hX), mul_one]
    rw [key, hκ]
    unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.ThetaTranslateProduct
    rw [div_eq_mul_inv]; ring
  · intro X hX
    have hD : T.ThetaTranslateProduct Bb X ≠ 0 := left_ne_zero_of_mul hX
    have hZ0 : T.ϑ (X + Z) ≠ 0 := right_ne_zero_of_mul hX
    obtain ⟨vA, vB, v0, v1, v2⟩ := intLinearCombination_cofactorList T n N B' Bb Z m hs X
    simp only [← hC] at vA vB v0 v1 v2
    have e := prod_filter_neg_sum_single_of_injective _ hk _ hc (fun v : Fin (n + N + 1 + 1) → ℤ => T.ϑ (T.intLinearCombination v (Fin.cons X C)))
    rw [hν, e]
    rw [Finset.prod_ne_zero_iff]
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases t with i | j | t
    · simp [BlockCoefficientFunction] at ht
    · rw [vB]; unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.ThetaTranslateProduct at hD
      exact (Finset.prod_ne_zero_iff.1 hD) j (Finset.mem_univ _)
    · fin_cases t
      · simp [BlockCoefficientFunction] at ht; omega
      · simp only [Fin.mk_one, Fin.isValue] at v1 ⊢; rw [v1, hε]; exact mul_ne_zero he hZ0
      · have h22 : T.ϑ (T.intLinearCombination (KeyIntegerVector n N m (Sum.inr (Sum.inr 2))) (Fin.cons X C)) ≠ 0 := by
          rw [v2, hε]; exact mul_ne_zero he hZ0
        exact h22

end PadicSections.G.Mv
