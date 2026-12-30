import Gln.AnabelianGeometry.Foundations.Valuations.NewtonBounds.NormReduction
import Gln.AnabelianGeometry.Foundations.Valuations.NewtonBounds.Newton

noncomputable section

namespace PadicSections
namespace G
namespace NewtonIdentityNorm

open Finset

variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem norm_mul_le_of_norm_le_one_of_le {x y : K} {g : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ g) :
    ‖x * y‖ ≤ g := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ ≤ g := by rw [one_mul]; exact hy

theorem norm_add_le_of_le_of_le {x y : K} {g : ℝ} (hx : ‖x‖ ≤ g) (hy : ‖y‖ ≤ g) :
    ‖x + y‖ ≤ g :=
  le_trans (IsUltrametricDist.norm_add_le_max x y) (max_le hx hy)

theorem norm_neg_one_pow_le_one (n : ℕ) : ‖((-1 : K) ^ n)‖ ≤ 1 := by
  rw [norm_pow, norm_neg, norm_one, one_pow]

theorem norm_multiset_prod_le_one₂ (t : Multiset K) (ht : ∀ x ∈ t, ‖x‖ ≤ 1) : ‖t.prod‖ ≤ 1 := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.prod_cons]
    exact norm_mul_le_of_norm_le_one_of_le (ht x (Multiset.mem_cons_self _ _))
      (ih fun y hy => ht y (Multiset.mem_cons_of_mem hy))

theorem norm_multiset_sum_le_one (t : Multiset K) (ht : ∀ x ∈ t, ‖x‖ ≤ 1) : ‖t.sum‖ ≤ 1 := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.sum_cons]
    exact norm_add_le_of_le_of_le (ht x (Multiset.mem_cons_self _ _))
      (ih fun y hy => ht y (Multiset.mem_cons_of_mem hy))

theorem norm_finset_sum_le_of_forall_le₂ {ι : Type} (s : Finset ι) (f : ι → K) {g : ℝ} (hg : 0 ≤ g)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ g) : ‖∑ i ∈ s, f i‖ ≤ g := by
  induction s using Finset.cons_induction with
  | empty => simpa using hg
  | cons x s hx ih =>
    rw [Finset.sum_cons]
    exact norm_add_le_of_le_of_le (hf x (Finset.mem_cons_self _ _))
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

theorem norm_es_le_one {r : ℕ} (a : Fin r → K) (ha : ∀ i, ‖a i‖ ≤ 1) (k : ℕ) :
    ‖NewtonIdentityPowerSums.es a k‖ ≤ 1 := by
  unfold NewtonIdentityPowerSums.es Multiset.esymm
  apply norm_multiset_sum_le_one
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  apply norm_multiset_prod_le_one₂
  intro y hy
  have := Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hy
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 this
  exact ha i

theorem norm_newton_power_sum_le_one {r : ℕ} (a : Fin r → K) (ha : ∀ i, ‖a i‖ ≤ 1) (k : ℕ) :
    ‖NewtonIdentityPowerSums.ps a k‖ ≤ 1 := by
  unfold NewtonIdentityPowerSums.ps
  apply norm_finset_sum_le_of_forall_le₂ _ _ zero_le_one
  intro i _
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i)

end NewtonIdentityNorm
end G
end PadicSections

namespace PadicSections
namespace G
namespace NewtonIdentityNorm

open Finset

variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem norm_factorial_mul_newton_term_sub_le (m j : ℕ) (hj : j ≤ m) (ea eb pa pb : K) (ε : ℝ)
    (h1 : ‖ea‖ ≤ 1) (h2 : ‖pb‖ ≤ 1) (hp : ‖pa - pb‖ ≤ ε)
    (he : ‖(j.factorial : K) * (ea - eb)‖ ≤ ε) :
    ‖(m.factorial : K) * ((-1) ^ j * ea * pa - (-1) ^ j * eb * pb)‖ ≤ ε := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hj
  have hcK : (m.factorial : K) = (j.factorial : K) * (c : K) := by rw [hc, Nat.cast_mul]
  have key : (m.factorial : K) * ((-1) ^ j * ea * pa - (-1) ^ j * eb * pb) =
      (-1) ^ j * ((m.factorial : K) * (ea * (pa - pb))) +
        (-1) ^ j * ((c : K) * (((j.factorial : K) * (ea - eb)) * pb)) := by
    rw [hcK]; ring
  rw [key]
  apply norm_add_le_of_le_of_le
  · exact norm_mul_le_of_norm_le_one_of_le (norm_neg_one_pow_le_one j)
      (norm_mul_le_of_norm_le_one_of_le (IsUltrametricDist.norm_natCast_le_one K _)
        (norm_mul_le_of_norm_le_one_of_le h1 hp))
  · refine norm_mul_le_of_norm_le_one_of_le (norm_neg_one_pow_le_one j)
      (norm_mul_le_of_norm_le_one_of_le (IsUltrametricDist.norm_natCast_le_one K _) ?_)
    rw [mul_comm]; exact norm_mul_le_of_norm_le_one_of_le h2 he

theorem newtonN2_holds : NewtonN2 K := by
  intro r s N a b ε hε ha hb hp k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  rcases k with _ | m
  · rw [NewtonIdentityPowerSums.es_zero_eq_one, NewtonIdentityPowerSums.es_zero_eq_one, sub_self, mul_zero,
      norm_zero]
    exact hε
  · have ha' := NewtonIdentityPowerSums.newton_identity_mul_esymm_eq_sum a (m + 1)
    have hb' := NewtonIdentityPowerSums.newton_identity_mul_esymm_eq_sum b (m + 1)
    have hrw : (((m + 1).factorial : ℕ) : K) * (NewtonIdentityPowerSums.es a (m + 1) - NewtonIdentityPowerSums.es b (m + 1)) =
        (-1) ^ (m + 1 + 1) * ∑ x ∈ antidiagonal (m + 1) with x.1 < m + 1,
          (m.factorial : K) * ((-1) ^ x.1 * NewtonIdentityPowerSums.es a x.1 * NewtonIdentityPowerSums.ps a x.2 -
            (-1) ^ x.1 * NewtonIdentityPowerSums.es b x.1 * NewtonIdentityPowerSums.ps b x.2) := by
      calc (((m + 1).factorial : ℕ) : K) * (NewtonIdentityPowerSums.es a (m + 1) - NewtonIdentityPowerSums.es b (m + 1))
          = (m.factorial : K) * (((m + 1 : ℕ) : K) * NewtonIdentityPowerSums.es a (m + 1) -
              ((m + 1 : ℕ) : K) * NewtonIdentityPowerSums.es b (m + 1)) := by
            rw [Nat.factorial_succ, Nat.cast_mul]; ring
        _ = _ := by rw [ha', hb', ← mul_sum, sum_sub_distrib]; ring
    rw [hrw]
    apply norm_mul_le_of_norm_le_one_of_le (norm_neg_one_pow_le_one _)
    apply norm_finset_sum_le_of_forall_le₂ _ _ hε
    intro x hx
    rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at hx
    obtain ⟨hs, hlt⟩ := hx
    exact norm_factorial_mul_newton_term_sub_le m x.1 (by omega) _ _ _ _ _
      (norm_es_le_one a ha _) (norm_newton_power_sum_le_one b hb _)
      (hp x.2 (by omega) (by omega)) (ih x.1 hlt (by omega))

end NewtonIdentityNorm
end G
end PadicSections
