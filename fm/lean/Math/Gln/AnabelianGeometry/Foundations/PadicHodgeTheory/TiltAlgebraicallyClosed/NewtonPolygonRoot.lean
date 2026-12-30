import Mathlib
noncomputable section
open Classical Polynomial
namespace PadicSections.G.TiltAlgebraicClosedness
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem norm_coeff_prod_mul_pow_le (ρ : ℝ) (hρ : 0 ≤ ρ) (s : Multiset K) (hs : ∀ z ∈ s, ρ ≤ ‖z‖) (i : ℕ) :
    ‖((s.map fun z => X - C z).prod).coeff i‖ * ρ ^ i ≤
      ‖((s.map fun z => X - C z).prod).coeff 0‖ := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    rcases i with _ | i
    · simp
    · simp
  | cons z t ih =>
    have hz := hs z (Multiset.mem_cons_self z t)
    have ht : ∀ w ∈ t, ρ ≤ ‖w‖ := fun w hw => hs w (Multiset.mem_cons_of_mem hw)
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm (X - C z)]
    set P := (t.map fun z => X - C z).prod
    rcases i with _ | i
    · simp
    · rw [coeff_mul_X_sub_C, mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_mul, norm_neg]
      have h1 := ih ht i
      have h2 := ih ht (i + 1)
      calc ‖P.coeff i - P.coeff (i + 1) * z‖ * ρ ^ (i + 1)
          ≤ max (‖P.coeff i‖ * ρ ^ (i + 1)) (‖P.coeff (i + 1) * z‖ * ρ ^ (i + 1)) := by
            rw [← max_mul_of_nonneg _ _ (by positivity)]
            gcongr
            rw [sub_eq_add_neg, ← norm_neg (P.coeff (i + 1) * z)]
            exact IsUltrametricDist.norm_add_le_max _ _
        _ ≤ ‖P.coeff 0‖ * ‖z‖ := max_le
            (by rw [pow_succ, ← mul_assoc]; exact mul_le_mul h1 hz hρ (norm_nonneg _))
            (by rw [norm_mul, mul_right_comm]; exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

theorem exists_root_norm_coeff_mul_pow_le [IsAlgClosed K] (S : K[X]) (hS : S.Monic) (hd : 0 < S.natDegree) :
    ∃ y, S.eval y = 0 ∧ ∀ i, ‖S.coeff i‖ * ‖y‖ ^ i ≤ ‖S.coeff 0‖ := by
  have hc := IsAlgClosed.card_roots_eq_natDegree (p := S)
  have hne : S.roots ≠ 0 := by
    intro h; rw [h, Multiset.card_zero] at hc; omega
  obtain ⟨y, hy, hmin⟩ := Multiset.exists_min_image (fun z => ‖z‖) hne
  refine ⟨y, ((mem_roots hS.ne_zero).1 hy).eq_zero, fun i => ?_⟩
  have e := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hS hc
  rw [← e]
  exact norm_coeff_prod_mul_pow_le ‖y‖ (norm_nonneg _) S.roots hmin i

end PadicSections.G.TiltAlgebraicClosedness
