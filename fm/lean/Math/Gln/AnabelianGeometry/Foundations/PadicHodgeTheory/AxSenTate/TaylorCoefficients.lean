import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
noncomputable section
open Classical Polynomial
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

theorem taylor_prod_coeff_eq_zero_of_card_lt (x : ℂ_[l]) (s : Multiset ℂ_[l]) (q : ℕ) (hq : Multiset.card s < q) :
    (taylor x (s.map fun z => X - C z).prod).coeff q = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_taylor, natDegree_multiset_prod_X_sub_C_eq_card]
  exact hq

theorem norm_taylor_prod_coeff_le (x : ℂ_[l]) (Δ : ℝ) (hΔ : 0 ≤ Δ) (s : Multiset ℂ_[l])
    (hs : ∀ z ∈ s, ‖x - z‖ ≤ Δ) (q : ℕ) :
    ‖(taylor x (s.map fun z => X - C z).prod).coeff q‖ ≤ Δ ^ (Multiset.card s - q) := by
  induction s using Multiset.induction_on generalizing q with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, taylor_one, coeff_C, Multiset.card_zero]
    split_ifs <;> simp
  | cons z t ih =>
    have ht : ∀ w ∈ t, ‖x - w‖ ≤ Δ := fun w hw => hs w (Multiset.mem_cons_of_mem hw)
    have hz : ‖x - z‖ ≤ Δ := hs z (Multiset.mem_cons_self z t)
    have e : taylor x ((z ::ₘ t).map fun z => X - C z).prod =
        X * taylor x (t.map fun z => X - C z).prod + C (x - z) * taylor x (t.map fun z => X - C z).prod := by
      rw [Multiset.map_cons, Multiset.prod_cons, taylor_mul, map_sub, taylor_X, taylor_C, map_sub]
      ring
    rw [e, Multiset.card_cons]
    set T := taylor x (t.map fun z => X - C z).prod
    set n := Multiset.card t
    rcases q with _ | q
    · rw [coeff_add, coeff_X_mul_zero, zero_add, coeff_C_mul, norm_mul]
      calc ‖x - z‖ * ‖T.coeff 0‖ ≤ Δ * Δ ^ (n - 0) := mul_le_mul hz (ih ht 0) (norm_nonneg _) hΔ
        _ = Δ ^ (n + 1 - 0) := by rw [Nat.sub_zero, Nat.sub_zero, pow_succ']
    · rw [coeff_add, coeff_X_mul, coeff_C_mul]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · have := ih ht q
        rwa [show n + 1 - (q + 1) = n - q by omega]
      · rw [norm_mul]
        rcases Nat.lt_or_ge n (q + 1) with h | h
        · rw [taylor_prod_coeff_eq_zero_of_card_lt x t (q + 1) h, norm_zero, mul_zero]; positivity
        · calc ‖x - z‖ * ‖T.coeff (q + 1)‖ ≤ Δ * Δ ^ (n - (q + 1)) :=
                mul_le_mul hz (ih ht (q + 1)) (norm_nonneg _) hΔ
            _ = Δ ^ (n + 1 - (q + 1)) := by rw [← pow_succ']; congr 1; omega

end PadicSections.G.SectionDatumSenTheory
