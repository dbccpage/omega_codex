import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.SignedExponentVectors
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.RegularThetaProduct

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem exists_signs_sum_eq (m : ℕ) (hm : 2 ≤ m) :
    ∃ σ : Fin (m ^ 2) → ℤ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ ∑ i, σ i = m := by
  obtain ⟨a, ha⟩ := Nat.even_mul_succ_self m
  have hq : m ^ 2 + m = a + a := by rw [← ha]; ring
  have hmm : m ≤ m ^ 2 := by nlinarith
  refine ⟨fun i => if (i : ℕ) < a then 1 else -1, fun i => by by_cases h : (i : ℕ) < a <;> simp [h], ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < a then (1 : ℤ) else -1) (m ^ 2)]
  generalize hM : m ^ 2 = M at hq hmm ⊢
  have haM : a ≤ M := by omega
  obtain ⟨b, rfl⟩ : ∃ b, M = a + b := ⟨M - a, by omega⟩
  rw [Finset.sum_range_add]
  have e1 : ∑ x ∈ Finset.range a, (if x < a then (1 : ℤ) else -1) = a := by
    rw [Finset.sum_congr rfl (fun x hx => if_pos (Finset.mem_range.1 hx))]; simp
  have e2 : ∑ x ∈ Finset.range b, (if a + x < a then (1 : ℤ) else -1) = -b := by
    rw [Finset.sum_congr rfl (fun x _ => if_neg (by omega))]; simp
  rw [e1, e2]
  omega

theorem intLinearCombination_pullbackCoeffVector {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) {N : ℕ} (mm : ℤ)
    (i0 i : Fin N) (X A : T.M) (B : Fin N → T.M) (hs : ∑ j, B j = mm • A) :
    T.intLinearCombination (PullbackCoeffVector N mm i0 i) (Fin.cons X (Fin.cons A B)) = X + B i := by
  unfold PullbackCoeffVector
  rw [intLinearCombination_cons, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, one_smul, sub_smul, Finset.sum_sub_distrib, ite_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hi : i = i0
  · simp only [hi, if_true, one_smul, hs]; abel
  · simp only [hi, if_false, zero_smul, Finset.sum_const_zero, sub_zero, zero_add]

theorem intCombination_smul {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) {r : ℕ} (c : ℤ)
    (v : Fin r → ℤ) (Y : Fin r → T.M) : T.intLinearCombination (c • v) Y = c • T.intLinearCombination v Y := by
  unfold ThetaVarietyData.intLinearCombination
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem intCombination_pullbackVector_none {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) {N : ℕ} (mm : ℤ)
    (i0 : Fin N) (σ : Fin N → ℤ) (X A : T.M) (B : Fin N → T.M) :
    T.intLinearCombination (SignedPullbackVectorFamily N mm i0 σ none) (Fin.cons X (Fin.cons A B)) = mm • X + A := by
  simp only [SignedPullbackVectorFamily]
  rw [intLinearCombination_cons, Fin.sum_univ_succ]
  simp

theorem intCombination_pullbackVector_some {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) {N : ℕ} (mm : ℤ)
    (i0 : Fin N) (σ : Fin N → ℤ) (i : Fin N) (X A : T.M) (B : Fin N → T.M) (hs : ∑ j, B j = mm • A) :
    T.intLinearCombination (SignedPullbackVectorFamily N mm i0 σ (some i)) (Fin.cons X (Fin.cons A B)) = σ i • (X + B i) := by
  simp only [SignedPullbackVectorFamily]
  rw [intCombination_smul, intLinearCombination_pullbackCoeffVector T mm i0 i X A B hs]

end PadicSections.G.ThetaVarieties
