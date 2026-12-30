import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ProductSections.FromSquareTheorem
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.Main

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

def InsertZerosMiddle {r : ℕ} (v : Fin (r + 2) → ℤ) : Fin (r + 4) → ℤ :=
  Fin.cons (v 0) (Fin.cons (v 1) (Fin.cons 0 (Fin.cons 0 fun j => v j.succ.succ)))

def InsertZerosFront {r : ℕ} (v : Fin (r + 2) → ℤ) : Fin (r + 4) → ℤ :=
  Fin.cons 0 (Fin.cons 0 (Fin.cons (v 0) (Fin.cons (v 1) fun j => v j.succ.succ)))

def InsertZerosDifference {r : ℕ} (ν : (Fin (r + 2) → ℤ) →₀ ℤ) : (Fin (r + 4) → ℤ) →₀ ℤ :=
  ν.mapDomain InsertZerosMiddle - ν.mapDomain InsertZerosFront

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem intLinearCombination_insertZerosMiddle (T : ThetaVarietyData K Ω) {r : ℕ} (v : Fin (r + 2) → ℤ) (X1 X2 Y1 Y2 : T.M) (B : Fin r → T.M) :
    T.intLinearCombination (InsertZerosMiddle v) (Fin.cons X1 (Fin.cons X2 (Fin.cons Y1 (Fin.cons Y2 B)))) =
      T.intLinearCombination v (Fin.cons X1 (Fin.cons X2 B)) := by
  simp [ThetaVarietyData.intLinearCombination, InsertZerosMiddle, Fin.sum_univ_succ]

theorem intLinearCombination_insertZerosFront (T : ThetaVarietyData K Ω) {r : ℕ} (v : Fin (r + 2) → ℤ) (X1 X2 Y1 Y2 : T.M) (B : Fin r → T.M) :
    T.intLinearCombination (InsertZerosFront v) (Fin.cons X1 (Fin.cons X2 (Fin.cons Y1 (Fin.cons Y2 B)))) =
      T.intLinearCombination v (Fin.cons Y1 (Fin.cons Y2 B)) := by
  simp [ThetaVarietyData.intLinearCombination, InsertZerosFront, Fin.sum_univ_succ]

theorem prod_insertZerosMiddle_eq_prod_insertZerosFront (hQz : QuadraticProductRelation) {r : ℕ} (Q : (Fin (r + 4) → ℤ) → Ωˣ) (hQ : IsQuadraticUnitsFunction Q)
    (ν : (Fin (r + 2) → ℤ) →₀ ℤ) (hK : K2 (InsertZerosDifference ν)) :
    (ν.prod fun v n => (Q (InsertZerosMiddle v) : Ω) ^ n) = ν.prod fun v n => (Q (InsertZerosFront v) : Ω) ^ n := by
  have h := hQz Ω (r + 4) Q hQ (InsertZerosDifference ν) hK
  unfold InsertZerosDifference at h
  rw [sub_eq_add_neg, Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _),
    Finsupp.prod_neg_index (fun _ => zpow_zero _)] at h
  simp only [zpow_neg] at h
  rw [Finsupp.prod_inv] at h
  rw [Finsupp.prod_mapDomain_index (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _),
    Finsupp.prod_mapDomain_index (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)] at h
  have h2 := mul_inv_eq_one.1 h
  have h3 := congrArg (fun u : Ωˣ => (u : Ω)) h2
  simpa [Finsupp.prod, Units.coe_prod, Units.val_zpow_eq_zpow_val] using h3

theorem zero_pow_mul_zero_pow {a b : ℕ} (h : 1 ≤ a + b) : (0 : ℤ) ^ a * 0 ^ b = 0 := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · have hb : b ≠ 0 := by omega
    simp [ha, zero_pow hb]
  · simp [zero_pow (Nat.pos_iff_ne_zero.1 ha)]

theorem sum_monomial_eq_zero_of_degree_le_two {r : ℕ} (ν : (Fin (r + 2) → ℤ) →₀ ℤ)
    (a0 : (ν.sum fun v n => n * v 0) = 0) (a1 : (ν.sum fun v n => n * v 1) = 0)
    (b00 : (ν.sum fun v n => n * v 0 ^ 2) = 0) (b11 : (ν.sum fun v n => n * v 1 ^ 2) = 0)
    (b01 : (ν.sum fun v n => n * (v 0 * v 1)) = 0)
    (c0 : ∀ j : Fin r, (ν.sum fun v n => n * (v 0 * v j.succ.succ)) = 0)
    (c1 : ∀ j : Fin r, (ν.sum fun v n => n * (v 1 * v j.succ.succ)) = 0)
    (x y : ℕ) (e : Fin r → ℕ) (hc : 1 ≤ x + y) (hce : x + y + ∑ j, e j ≤ 2) :
    (∑ v ∈ ν.support, ν v * (v 0 ^ x * v 1 ^ y * ∏ j, v j.succ.succ ^ e j)) = 0 := by
  by_cases h0 : ∑ j, e j = 0
  · have he : ∀ j, e j = 0 := fun j => Finset.sum_eq_zero_iff.1 h0 j (Finset.mem_univ _)
    simp only [he, pow_zero, Finset.prod_const_one, mul_one]
    have : (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨ (x = 0 ∧ y = 2) := by
      omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [Finsupp.sum] using a0
    · simpa [Finsupp.sum] using a1
    · simpa [Finsupp.sum] using b00
    · simpa [Finsupp.sum] using b01
    · simpa [Finsupp.sum] using b11
  · have hs1 : ∑ j, e j = 1 := by omega
    have hxy : x + y = 1 := by omega
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    have hej : e j = 1 := by
      have := Finset.single_le_sum (f := e) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    have jumpPattern_of_ne : ∀ i, i ≠ j → e i = 0 := by
      intro i hi
      have := Finset.add_le_sum (f := e) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
        (Finset.mem_univ j) hi
      omega
    have hp : ∀ v : Fin (r + 2) → ℤ, (∏ i, v i.succ.succ ^ e i) = v j.succ.succ := by
      intro v
      rw [Finset.prod_eq_single j (fun i _ hi => by rw [jumpPattern_of_ne i hi, pow_zero])
        (fun h => absurd (Finset.mem_univ j) h), hej, pow_one]
    simp only [hp]
    have : (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [Finsupp.sum] using c0 j
    · simpa [Finsupp.sum] using c1 j

theorem insertZeros_k2 {r : ℕ} (ν : (Fin (r + 2) → ℤ) →₀ ℤ)
    (a0 : (ν.sum fun v n => n * v 0) = 0) (a1 : (ν.sum fun v n => n * v 1) = 0)
    (b00 : (ν.sum fun v n => n * v 0 ^ 2) = 0) (b11 : (ν.sum fun v n => n * v 1 ^ 2) = 0)
    (b01 : (ν.sum fun v n => n * (v 0 * v 1)) = 0)
    (c0 : ∀ j : Fin r, (ν.sum fun v n => n * (v 0 * v j.succ.succ)) = 0)
    (c1 : ∀ j : Fin r, (ν.sum fun v n => n * (v 1 * v j.succ.succ)) = 0) :
    K2 (InsertZerosDifference ν) := by
  intro q hq
  unfold InsertZerosDifference
  rw [Finsupp.sum_sub_index (fun _ _ _ => by ring),
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring),
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  have hD : ∀ v : Fin (r + 2) → ℤ, MvPolynomial.eval (InsertZerosMiddle v) q - MvPolynomial.eval (InsertZerosFront v) q =
      ∑ m ∈ q.support, MvPolynomial.coeff m q *
        ((∏ i, InsertZerosMiddle v i ^ m i) - ∏ i, InsertZerosFront v i ^ m i) := by
    intro v
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_sub_distrib]
    simp [mul_sub]
  have hmono : ∀ m ∈ q.support,
      (∑ v ∈ ν.support, ν v * ((∏ i, InsertZerosMiddle v i ^ m i) - ∏ i, InsertZerosFront v i ^ m i)) = 0 := by
    intro m hm
    have hdeg : (m.sum fun _ e => e) ≤ 2 := (MvPolynomial.le_totalDegree hm).trans hq
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ] at hdeg
    have s0 : ((0 : Fin (r + 3)).succ : Fin (r + 4)) = 1 := rfl
    have s1 : ((0 : Fin (r + 2)).succ.succ : Fin (r + 4)) = 2 := rfl
    have s2 : ((0 : Fin (r + 1)).succ.succ.succ : Fin (r + 4)) = 3 := rfl
    rw [s0, s1, s2] at hdeg
    set P : (Fin (r + 2) → ℤ) → ℤ := fun v => ∏ j : Fin r, v j.succ.succ ^ m j.succ.succ.succ.succ
    have e1 : ∀ v : Fin (r + 2) → ℤ, (∏ i, InsertZerosMiddle v i ^ m i) =
        (v 0 ^ m 0 * v 1 ^ m 1 * P v) * ((0 : ℤ) ^ m 2 * 0 ^ m 3) := by
      intro v
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [InsertZerosMiddle, Fin.cons_zero, Fin.cons_succ, P]
      rw [s0, s1, s2]; ring
    have e2 : ∀ v : Fin (r + 2) → ℤ, (∏ i, InsertZerosFront v i ^ m i) =
        (v 0 ^ m 2 * v 1 ^ m 3 * P v) * ((0 : ℤ) ^ m 0 * 0 ^ m 1) := by
      intro v
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [InsertZerosFront, Fin.cons_zero, Fin.cons_succ, P]
      rw [s0, s1, s2]; ring
    simp only [e1, e2]
    by_cases hA : 1 ≤ m 0 + m 1 <;> by_cases hB : 1 ≤ m 2 + m 3
    · simp [zero_pow_mul_zero_pow hA, zero_pow_mul_zero_pow hB]
    · have h2 : m 2 = 0 := by omega
      have h3 : m 3 = 0 := by omega
      have := sum_monomial_eq_zero_of_degree_le_two ν a0 a1 b00 b11 b01 c0 c1 (m 0) (m 1) (fun j => m j.succ.succ.succ.succ) hA
        (by omega)
      simp only [zero_pow_mul_zero_pow hA, h2, h3, pow_zero, mul_one, mul_zero, sub_zero]
      exact this
    · have h0 : m 0 = 0 := by omega
      have h1 : m 1 = 0 := by omega
      have := sum_monomial_eq_zero_of_degree_le_two ν a0 a1 b00 b11 b01 c0 c1 (m 2) (m 3) (fun j => m j.succ.succ.succ.succ) hB
        (by omega)
      simp only [zero_pow_mul_zero_pow hB, h0, h1, pow_zero, mul_one, mul_zero, zero_sub, mul_neg,
        Finset.sum_neg_distrib, neg_eq_zero]
      exact this
    · have h0 : m 0 = 0 := by omega
      have h1 : m 1 = 0 := by omega
      have h2 : m 2 = 0 := by omega
      have h3 : m 3 = 0 := by omega
      simp [h0, h1, h2, h3]
  unfold Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub, hD, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm => ?_
  have := hmono m hm
  calc (∑ v ∈ ν.support, ν v * (MvPolynomial.coeff m q *
        ((∏ i, InsertZerosMiddle v i ^ m i) - ∏ i, InsertZerosFront v i ^ m i)))
      = MvPolynomial.coeff m q * ∑ v ∈ ν.support, ν v *
        ((∏ i, InsertZerosMiddle v i ^ m i) - ∏ i, InsertZerosFront v i ^ m i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    _ = 0 := by rw [this, mul_zero]

end PadicSections.G.ZarhinThetaJacobians
