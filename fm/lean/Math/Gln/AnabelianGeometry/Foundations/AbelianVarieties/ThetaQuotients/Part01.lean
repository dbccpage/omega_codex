import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.Defs

noncomputable section

namespace PadicSections.G.ThetaQuotientsPart01

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaQuotientsDefs

theorem core {r : ℕ} (ν : (Fin (r + 1) → ℤ) →₀ ℤ)
    (h1 : (ν.sum fun v n => n * v 0) = 0) (h2 : (ν.sum fun v n => n * v 0 ^ 2) = 0)
    (h3 : ∀ j : Fin r, (ν.sum fun v n => n * (v 0 * v j.succ)) = 0)
    (c : ℕ) (e : Fin r → ℕ) (hc : 1 ≤ c) (hce : c + ∑ j, e j ≤ 2) :
    (∑ v ∈ ν.support, ν v * (v 0 ^ c * ∏ j, v j.succ ^ e j)) = 0 := by
  classical
  by_cases h0 : ∑ j, e j = 0
  · have he : ∀ j, e j = 0 := fun j => by
      have := Finset.sum_eq_zero_iff.1 h0 j (Finset.mem_univ _); exact this
    simp only [he, pow_zero, Finset.prod_const_one, mul_one]
    have : c = 1 ∨ c = 2 := by omega
    rcases this with rfl | rfl
    · simpa [Finsupp.sum] using h1
    · simpa [Finsupp.sum] using h2
  · have hc1 : c = 1 := by omega
    have hs1 : ∑ j, e j = 1 := by omega
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    have hej : e j = 1 := by
      have := Finset.single_le_sum (f := e) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    have jumpPattern_of_ne : ∀ i, i ≠ j → e i = 0 := by
      intro i hi
      have := Finset.add_le_sum (f := e) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
        (Finset.mem_univ j) hi
      omega
    have hp : ∀ v : Fin (r + 1) → ℤ, (∏ i, v i.succ ^ e i) = v j.succ := by
      intro v
      rw [Finset.prod_eq_single j (fun i _ hi => by rw [jumpPattern_of_ne i hi, pow_zero])
        (fun h => absurd (Finset.mem_univ j) h), hej, pow_one]
    simp only [hp, hc1, pow_one]
    simpa [Finsupp.sum] using h3 j

theorem hk2 : LiftAnnihilatesDegreeTwo := by
  classical
  intro r ν h1 h2 h3 q hq
  unfold lift
  rw [Finsupp.sum_sub_index (fun _ _ _ => by ring),
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring),
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  have hD : ∀ v : Fin (r + 1) → ℤ, MvPolynomial.eval (i1 v) q - MvPolynomial.eval (i2 v) q =
      ∑ m ∈ q.support, MvPolynomial.coeff m q *
        ((∏ i, i1 v i ^ m i) - ∏ i, i2 v i ^ m i) := by
    intro v
    rw [CompatibilityTheory.MvPolynomial.eval_eq', CompatibilityTheory.MvPolynomial.eval_eq', ← Finset.sum_sub_distrib]
    simp [mul_sub]
  have hmono : ∀ m ∈ q.support,
      (∑ v ∈ ν.support, ν v * ((∏ i, i1 v i ^ m i) - ∏ i, i2 v i ^ m i)) = 0 := by
    intro m hm
    have hdeg : (m.sum fun _ e => e) ≤ 2 := (MvPolynomial.le_totalDegree hm).trans hq
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ, Fin.sum_univ_succ] at hdeg
    rw [show (Fin.succ 0 : Fin (r + 2)) = 1 from rfl] at hdeg
    have e1 : ∀ v : Fin (r + 1) → ℤ, (∏ i, i1 v i ^ m i) =
        v 0 ^ m 0 * (0 ^ m 1 * ∏ j : Fin r, v j.succ ^ m j.succ.succ) := by
      intro v; simp [Fin.prod_univ_succ, i1, Fin.tail]
    have e2 : ∀ v : Fin (r + 1) → ℤ, (∏ i, i2 v i ^ m i) =
        0 ^ m 0 * (v 0 ^ m 1 * ∏ j : Fin r, v j.succ ^ m j.succ.succ) := by
      intro v; simp [Fin.prod_univ_succ, i2]
    simp only [e1, e2]
    rcases Nat.eq_zero_or_pos (m 0) with ha | ha <;>
      rcases Nat.eq_zero_or_pos (m 1) with hb | hb
    · simp [ha, hb]
    · have := core ν h1 h2 h3 (m 1) (fun j => m j.succ.succ) hb (by omega)
      simp only [ha, pow_zero, zero_pow (Nat.pos_iff_ne_zero.1 hb),
        zero_mul, one_mul, zero_sub, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]
      exact this
    · have := core ν h1 h2 h3 (m 0) (fun j => m j.succ.succ) ha (by omega)
      simp only [hb, zero_pow (Nat.pos_iff_ne_zero.1 ha), pow_zero, one_mul, zero_mul, sub_zero]
      simpa [mul_assoc] using this
    · simp [zero_pow (Nat.pos_iff_ne_zero.1 ha), zero_pow (Nat.pos_iff_ne_zero.1 hb)]
  unfold Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub, hD, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm => ?_
  have := hmono m hm
  calc (∑ v ∈ ν.support, ν v * (MvPolynomial.coeff m q * ((∏ i, i1 v i ^ m i) - ∏ i, i2 v i ^ m i)))
      = MvPolynomial.coeff m q * ∑ v ∈ ν.support, ν v * ((∏ i, i1 v i ^ m i) - ∏ i, i2 v i ^ m i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    _ = 0 := by rw [this, mul_zero]

end PadicSections.G.ThetaQuotientsPart01
