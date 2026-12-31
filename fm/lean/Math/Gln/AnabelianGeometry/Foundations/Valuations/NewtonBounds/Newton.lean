import Gln.AnabelianGeometry.Foundations.Valuations.NewtonBounds.Defs

noncomputable section

namespace PadicSections
namespace G
namespace NewtonIdentityPowerSums

open Finset

variable {K : Type} [Field K]

theorem newton_identity_mul_esymm_eq_sum {r : ℕ} (a : Fin r → K) (k : ℕ) :
    (k : K) * es a k = (-1) ^ (k + 1) *
      ∑ x ∈ antidiagonal k with x.1 < k, (-1) ^ x.1 * es a x.1 * ps a x.2 := by
  have h := congrArg (MvPolynomial.aeval a) (MvPolynomial.mul_esymm_eq_sum (Fin r) K k)
  simpa [map_mul, map_sum, MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, es, ps]
    using h

theorem es_zero_eq_one {r : ℕ} (a : Fin r → K) : es a 0 = 1 := by
  simp [es, Multiset.esymm, Multiset.powersetCard_zero_left]

variable (v : AddValuation K (WithTop ℚ))

theorem le_valuation_mul_of_nonneg_of_le {x y : K} {g : WithTop ℚ} (hx : 0 ≤ v x) (hy : g ≤ v y) :
    g ≤ v (x * y) := by
  rw [v.map_mul]; exact le_add_of_nonneg_of_le hx hy

theorem zero_le_valuation_natCast (n : ℕ) : (0 : WithTop ℚ) ≤ v (n : K) := by
  induction n with
  | zero => rw [Nat.cast_zero, AddValuation.map_zero]; exact le_top
  | succ n ih => rw [Nat.cast_succ]; exact v.map_le_add ih (by rw [AddValuation.map_one])

theorem val_neg_one_pow_nonneg (n : ℕ) : (0 : WithTop ℚ) ≤ v ((-1 : K) ^ n) := by
  rw [AddValuation.map_pow, AddValuation.map_neg, AddValuation.map_one, smul_zero]

theorem valuation_multiset_prod_nonneg (t : Multiset K) (ht : ∀ x ∈ t, 0 ≤ v x) : 0 ≤ v t.prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.prod_cons]
    exact le_valuation_mul_of_nonneg_of_le v (ht x (Multiset.mem_cons_self _ _))
      (ih fun y hy => ht y (Multiset.mem_cons_of_mem hy))

theorem valuation_multiset_sum_nonneg (t : Multiset K) (ht : ∀ x ∈ t, 0 ≤ v x) : 0 ≤ v t.sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.sum_cons]
    exact v.map_le_add (ht x (Multiset.mem_cons_self _ _))
      (ih fun y hy => ht y (Multiset.mem_cons_of_mem hy))

theorem valuation_es_nonneg {r : ℕ} (a : Fin r → K) (ha : ∀ i, 0 ≤ v (a i)) (k : ℕ) :
    0 ≤ v (es a k) := by
  unfold es Multiset.esymm
  apply valuation_multiset_sum_nonneg
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  apply valuation_multiset_prod_nonneg
  intro y hy
  have := Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hy
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 this
  exact ha i

theorem ps_nonneg {r : ℕ} (a : Fin r → K) (ha : ∀ i, 0 ≤ v (a i)) (k : ℕ) :
    0 ≤ v (ps a k) := by
  unfold ps
  apply v.map_le_sum
  intro i _
  rw [AddValuation.map_pow]; exact nsmul_nonneg (ha i) _

theorem le_valuation_factorial_mul_newton_term_sub (m j : ℕ) (hj : j ≤ m) (ea eb pa pb : K) (κ : WithTop ℚ)
    (h1 : 0 ≤ v ea) (h2 : 0 ≤ v pb) (hp : κ ≤ v (pa - pb))
    (he : κ ≤ v ((j.factorial : K) * (ea - eb))) :
    κ ≤ v ((m.factorial : K) * ((-1) ^ j * ea * pa - (-1) ^ j * eb * pb)) := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hj
  have hcK : (m.factorial : K) = (j.factorial : K) * (c : K) := by rw [hc, Nat.cast_mul]
  have key : (m.factorial : K) * ((-1) ^ j * ea * pa - (-1) ^ j * eb * pb) =
      (-1) ^ j * ((m.factorial : K) * (ea * (pa - pb))) +
        (-1) ^ j * ((c : K) * (((j.factorial : K) * (ea - eb)) * pb)) := by
    rw [hcK]; ring
  rw [key]
  apply v.map_le_add
  · exact le_valuation_mul_of_nonneg_of_le v (val_neg_one_pow_nonneg v j)
      (le_valuation_mul_of_nonneg_of_le v (zero_le_valuation_natCast v _) (le_valuation_mul_of_nonneg_of_le v h1 hp))
  · refine le_valuation_mul_of_nonneg_of_le v (val_neg_one_pow_nonneg v j)
      (le_valuation_mul_of_nonneg_of_le v (zero_le_valuation_natCast v _) ?_)
    rw [mul_comm]; exact le_valuation_mul_of_nonneg_of_le v h2 he

theorem newtonLeaf_holds : NewtonLeaf v := by
  intro r s N a b κ ha hb hp k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  rcases k with _ | m
  · rw [es_zero_eq_one, es_zero_eq_one, sub_self, mul_zero,
      AddValuation.map_zero]
    exact le_top
  · have ha' := newton_identity_mul_esymm_eq_sum a (m + 1)
    have hb' := newton_identity_mul_esymm_eq_sum b (m + 1)
    have hrw : (((m + 1).factorial : ℕ) : K) * (es a (m + 1) - es b (m + 1)) =
        (-1) ^ (m + 1 + 1) * ∑ x ∈ antidiagonal (m + 1) with x.1 < m + 1,
          (m.factorial : K) * ((-1) ^ x.1 * es a x.1 * ps a x.2 -
            (-1) ^ x.1 * es b x.1 * ps b x.2) := by
      calc (((m + 1).factorial : ℕ) : K) * (es a (m + 1) - es b (m + 1))
          = (m.factorial : K) * (((m + 1 : ℕ) : K) * es a (m + 1) -
              ((m + 1 : ℕ) : K) * es b (m + 1)) := by
            rw [Nat.factorial_succ, Nat.cast_mul]; ring
        _ = _ := by rw [ha', hb', ← mul_sum, sum_sub_distrib]; ring
    rw [hrw]
    apply le_valuation_mul_of_nonneg_of_le v (val_neg_one_pow_nonneg v _)
    apply v.map_le_sum
    intro x hx
    rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at hx
    obtain ⟨hs, hlt⟩ := hx
    exact le_valuation_factorial_mul_newton_term_sub v m x.1 (by omega) _ _ _ _ _
      (valuation_es_nonneg v a ha _) (ps_nonneg v b hb _)
      (hp x.2 (by omega) (by omega)) (ih x.1 hlt (by omega))

end NewtonIdentityPowerSums
end G
end PadicSections
