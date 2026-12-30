import Mathlib
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels

section
variable {Ω Γ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ)

theorem valueGroup_mul_lt_mul_right {a b c : Γ} (h : a < b) (hc : c ≠ 0) : a * c < b * c :=
  lt_of_le_of_ne (mul_le_mul_left h.le c) fun he => h.ne (mul_right_cancel₀ hc he)

theorem valueGroup_pow_lt_pow_left {a b : Γ} (h : a < b) {m : ℕ} (hm : m ≠ 0) : a ^ m < b ^ m :=
  lt_of_le_of_ne (pow_le_pow_left' h.le m) fun he => h.ne ((pow_left_inj hm).mp he)

theorem valuation_root_le_newton_bound (P : Polynomial Ω) (hP : P.Monic) (γ : Γ)
    (hc : ∀ k < P.natDegree, w (P.coeff k) ≤ γ ^ (P.natDegree - k)) (x : Ω) (hx : P.eval x = 0) :
    w x ≤ γ := by
  by_contra h
  push Not at h
  have hx0 : w x ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  have hexp : P.eval x = ∑ k ∈ Finset.range P.natDegree, P.coeff k * x ^ k + x ^ P.natDegree := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul]
  have hlt : w (∑ k ∈ Finset.range P.natDegree, P.coeff k * x ^ k) < w x ^ P.natDegree := by
    refine Valuation.map_sum_lt' _ (lt_of_le_of_ne zero_le (pow_ne_zero _ hx0).symm) fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [map_mul, map_pow]
    calc w (P.coeff k) * w x ^ k ≤ γ ^ (P.natDegree - k) * w x ^ k := mul_le_mul_left (hc k hk') _
      _ < w x ^ (P.natDegree - k) * w x ^ k := valueGroup_mul_lt_mul_right (valueGroup_pow_lt_pow_left h (by omega)) (pow_ne_zero _ hx0)
      _ = w x ^ P.natDegree := by rw [← pow_add, Nat.sub_add_cancel hk'.le]
  have he : x ^ P.natDegree = -∑ k ∈ Finset.range P.natDegree, P.coeff k * x ^ k := by
    rw [hexp] at hx; linear_combination hx
  have := congrArg w he
  rw [Valuation.map_neg, map_pow] at this
  exact (ne_of_lt hlt) this.symm

theorem valuation_coeff_prod_X_sub_C_le (ρ : Γ) : ∀ s : Multiset Ω, (∀ x ∈ s, w x ≤ ρ) → ∀ k ≤ Multiset.card s,
    w ((s.map fun a => (X - C a : Polynomial Ω)).prod.coeff k) ≤ ρ ^ (Multiset.card s - k) := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _ k hk; simp at hk; subst hk; simp
  | cons a s ih =>
    intro hs k hk
    have ha : w a ≤ ρ := hs a (Multiset.mem_cons_self a s)
    have ih' := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm]
    rw [Multiset.card_cons] at hk ⊢
    set p := (s.map fun a => (X - C a : Polynomial Ω)).prod
    have hdeg : p.natDegree = Multiset.card s := natDegree_multiset_prod_X_sub_C_eq_card s
    cases k with
    | zero =>
      rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, map_mul, Valuation.map_neg]
      calc w (p.coeff 0) * w a ≤ ρ ^ Multiset.card s * ρ := mul_le_mul' (by simpa using ih' 0 (Nat.zero_le _)) ha
        _ = _ := by rw [Nat.sub_zero, pow_succ]
    | succ i =>
      rw [coeff_mul_X_sub_C]
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
      · exact (ih' i (by omega)).trans_eq (by congr 1; omega)
      · rw [map_mul]
        by_cases hi : i + 1 ≤ Multiset.card s
        · calc w (p.coeff (i + 1)) * w a ≤ ρ ^ (Multiset.card s - (i + 1)) * ρ := mul_le_mul' (ih' _ hi) ha
            _ = _ := by rw [← pow_succ]; congr 1; omega
        · have : p.coeff (i + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          rw [this, map_zero, zero_mul]; exact zero_le

theorem exists_root_valuation_eq_newton_bound [IsAlgClosed Ω] (P : Polynomial Ω) (hP : P.Monic) (γ : Γ)
    (hc : ∀ k < P.natDegree, w (P.coeff k) ≤ γ ^ (P.natDegree - k)) (k₀ : ℕ) (hk₀ : k₀ < P.natDegree)
    (h₀ : w (P.coeff k₀) = γ ^ (P.natDegree - k₀)) : ∃ x, P.eval x = 0 ∧ w x = γ := by
  have hcard : Multiset.card P.roots = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hne : P.roots ≠ 0 := by intro h; rw [h] at hcard; simp at hcard; omega
  obtain ⟨x, hx, hmax⟩ := Multiset.exists_max_image (fun y => w y) hne
  have hroot : P.eval x = 0 := by
    have := (mem_roots hP.ne_zero).1 hx; exact this
  refine ⟨x, hroot, le_antisymm (valuation_root_le_newton_bound w P hP γ hc x hroot) ?_⟩
  by_contra hlt
  push Not at hlt
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP hcard
  have h1 := valuation_coeff_prod_X_sub_C_le w (w x) P.roots (fun y hy => hmax y hy) k₀ (by omega)
  rw [hprod, hcard] at h1
  have h2 : w x ^ (P.natDegree - k₀) < γ ^ (P.natDegree - k₀) := valueGroup_pow_lt_pow_left hlt (by omega)
  exact absurd (h₀ ▸ h1) (not_le.2 h2)

end
end PadicSections.G.LocalCurveModels
