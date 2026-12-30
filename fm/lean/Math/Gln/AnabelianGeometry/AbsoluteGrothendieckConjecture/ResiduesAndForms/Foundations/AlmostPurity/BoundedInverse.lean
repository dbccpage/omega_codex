import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.TraceOneStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.Submultiplicativity

open MvPolynomial Filter Topology
open scoped NNReal ENNReal

namespace AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity

theorem shiftedWittValuationTerm_one_le (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    (i : ℕ) : shiftedWittValuationTerm p v 0 i ((1 : WittVector p L).coeff i) ≤ 1 := by
  cases i with
  | zero => rw [WittVector.one_coeff_zero]; simp [shiftedWittValuationTerm]
  | succ i =>
    rw [WittVector.one_coeff_eq_of_pos p L (i + 1) (Nat.succ_pos i), shiftedWittValuationTerm_zero_val]
    exact zero_le_one

theorem inv_bound {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p] [PerfectRing L p]
    (v : Valuation L ℝ≥0) (e w : WittVector p L) (ε : ℝ≥0) (hε : ε < 1)
    (he : ∀ i, shiftedWittValuationTerm p v 0 i (e.coeff i) ≤ ε) (hw : w = 1 + e * w) :
    ∀ m, shiftedWittValuationTerm p v 0 m (w.coeff m) ≤ 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m IH =>
    by_contra hgt
    push Not at hgt
    obtain ⟨i, hi, h1⟩ := shiftedWittValuationTerm_add v 0 m 1 (e * w)
    rw [← hw] at h1
    have h2 : shiftedWittValuationTerm p v 0 m (w.coeff m) ≤
        max (shiftedWittValuationTerm p v 0 i ((1 : WittVector p L).coeff i)) (shiftedWittValuationTerm p v 0 i ((e * w).coeff i)) :=
      h1.trans ((mul_le_mul_of_nonneg_right (inv_pow_le_one' p _) (by positivity)).trans
        (le_of_eq (one_mul _)))
    obtain ⟨a, b, hab, h3⟩ := mul_coeff_bound v 0 i e w
    have h4 : shiftedWittValuationTerm p v 0 i ((e * w).coeff i) ≤ ε * shiftedWittValuationTerm p v 0 b (w.coeff b) :=
      h3.trans ((mul_le_mul_of_nonneg_right (inv_pow_le_one' p _) (by positivity)).trans
        (by rw [one_mul]; exact mul_le_mul_of_nonneg_right (he a) (by positivity)))
    by_cases hb : b < m
    · have h5 : shiftedWittValuationTerm p v 0 i ((e * w).coeff i) ≤ 1 :=
        h4.trans ((mul_le_mul' hε.le (IH b hb)).trans (le_of_eq (one_mul _)))
      exact absurd (h2.trans (max_le (shiftedWittValuationTerm_one_le p v i) h5)) (not_le.2 hgt)
    · have hbm : b = m := by omega
      subst hbm
      have h6 : shiftedWittValuationTerm p v 0 b (w.coeff b) ≤ max 1 (ε * shiftedWittValuationTerm p v 0 b (w.coeff b)) :=
        h2.trans (max_le_max (shiftedWittValuationTerm_one_le p v i) h4)
      rcases le_total 1 (ε * shiftedWittValuationTerm p v 0 b (w.coeff b)) with h7 | h7
      · rw [max_eq_right h7] at h6
        have hpos : 0 < shiftedWittValuationTerm p v 0 b (w.coeff b) := lt_trans one_pos hgt
        have : 1 ≤ ε := by
          by_contra hlt; push Not at hlt
          have := mul_lt_mul_of_pos_right hlt hpos
          rw [one_mul] at this
          exact absurd h6 (not_le.2 this)
        exact absurd hε (not_lt.2 this)
      · rw [max_eq_left h7] at h6
        exact absurd h6 (not_le.2 hgt)

theorem wAct_wAct (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] {L : Type*} [Field L]
    [MulSemiringAction G L] (g h : G) (t : WittVector p L) :
    wAct p g (wAct p h t) = wAct p (g * h) t := by
  ext n
  simp [wAct, WittVector.map_coeff, mul_smul]

theorem wAct_sum_inv (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] [Fintype G] {L : Type*}
    [Field L] [MulSemiringAction G L] (g : G) (t : WittVector p L) :
    wAct p g (∑ h : G, wAct p h t) = ∑ h : G, wAct p h t := by
  rw [map_sum]
  simp only [wAct_wAct]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)

end AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity
