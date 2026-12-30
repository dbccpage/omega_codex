import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.Untilts
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.GaussFields.H1

open Polynomial

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {p : ℕ} [hp : Fact p.Prime]

theorem af1_norm_root_one {ζ : K} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) : ‖ζ‖ = 1 := by
  have : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).mp this

theorem af1_norm_one_sub_pow_le {ζ : K} (hζ : ‖ζ‖ ≤ 1) (j : ℕ) : ‖1 - ζ ^ j‖ ≤ ‖1 - ζ‖ := by
  have h : 1 - ζ ^ j = (∑ i ∈ Finset.range j, ζ ^ i) * (1 - ζ) := by
    have := geom_sum_mul ζ j
    linear_combination this
  rw [h, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hζ

theorem af1_norm_prim_eq {ζ μ : K} (hζ : IsPrimitiveRoot ζ p) (hμ : IsPrimitiveRoot μ p) :
    ‖1 - μ‖ = ‖1 - ζ‖ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have n1 : ∀ {η : K}, IsPrimitiveRoot η p → ‖η‖ ≤ 1 := fun h =>
    (af1_norm_root_one hp.out.ne_zero h.pow_eq_one).le
  obtain ⟨i, _, hi⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
  obtain ⟨k, _, hk⟩ := hμ.eq_pow_of_pow_eq_one hζ.pow_eq_one
  apply le_antisymm
  · rw [← hi]; exact af1_norm_one_sub_pow_le (n1 hζ) i
  · rw [← hk]; exact af1_norm_one_sub_pow_le (n1 hμ) k

theorem norm_primitiveRoot_sub_one_pow_pred {ζ : K} (hζ : IsPrimitiveRoot ζ p) : ‖ζ - 1‖ ^ (p - 1) = ‖(p : K)‖ := by
  have h1 : ((p : ℕ) : K) = ∏ μ ∈ primitiveRoots p K, (1 - μ) := by
    have := congrArg (Polynomial.eval (1 : K)) (cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
    rw [eval_one_cyclotomic_prime, eval_prod] at this
    simpa using this
  rw [h1, norm_prod, Finset.prod_congr rfl (g := fun _ => ‖1 - ζ‖), Finset.prod_const,
    hζ.card_primitiveRoots, Nat.totient_prime hp.out, norm_sub_rev]
  intro μ hμ
  exact af1_norm_prim_eq hζ ((mem_primitiveRoots hp.out.pos).mp hμ)

theorem norm_root_primitiveRoot_sub_one_pow {ζ₁ ζ₂ : K} (hζ : IsPrimitiveRoot ζ₁ p) (h2 : ζ₂ ^ p = ζ₁)
    (hp0 : 0 < ‖(p : K)‖) (hp1 : ‖(p : K)‖ < 1) : ‖ζ₂ - 1‖ ^ p = ‖ζ₁ - 1‖ := by
  classical
  have hpp := hp.out
  set a1 := ‖ζ₁ - 1‖ with ha1
  set a2 := ‖ζ₂ - 1‖ with ha2
  have hN1 := norm_primitiveRoot_sub_one_pow_pred hζ
  have hp1' : 1 ≤ p - 1 := by have := hpp.two_le; omega
  have ha1pos : 0 < a1 := by
    rcases (norm_nonneg (ζ₁ - 1)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : ‖(p : K)‖ = 0 := by rw [← hN1, ← h, zero_pow (by omega)]
      linarith
  have ha1lt : a1 < 1 := by
    by_contra hc
    push_neg at hc
    have : 1 ≤ a1 ^ (p - 1) := one_le_pow₀ hc
    linarith
  have hprod : ζ₁ - 1 = ∏ μ ∈ nthRootsFinset p (1 : K), (ζ₂ - μ) := by
    have := congrArg (Polynomial.eval ζ₂) (X_pow_sub_one_eq_prod hpp.pos hζ)
    rw [eval_sub, eval_pow, eval_X, eval_one, h2, eval_prod] at this
    simpa using this
  have hroot : ∀ μ ∈ nthRootsFinset p (1 : K), ‖1 - μ‖ ≤ a1 := by
    intro μ hμ
    have hμp : μ ^ p = 1 := (mem_nthRootsFinset hpp.pos 1).mp hμ
    have : NeZero p := ⟨hpp.ne_zero⟩
    obtain ⟨i, _, hi⟩ := hζ.eq_pow_of_pow_eq_one hμp
    rw [← hi, ha1, norm_sub_rev ζ₁ 1]
    exact af1_norm_one_sub_pow_le (af1_norm_root_one hpp.ne_zero hζ.pow_eq_one).le i
  have hcard : (nthRootsFinset p (1 : K)).card = p := hζ.card_nthRootsFinset
  have hlt : a1 < a2 := by
    by_contra hc
    push_neg at hc
    have hle : ∀ μ ∈ nthRootsFinset p (1 : K), ‖ζ₂ - μ‖ ≤ a1 := by
      intro μ hμ
      have : ζ₂ - μ = (ζ₂ - 1) + (1 - μ) := by ring
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hc (hroot μ hμ))
    have : a1 ≤ a1 ^ p := by
      calc a1 = ∏ μ ∈ nthRootsFinset p (1 : K), ‖ζ₂ - μ‖ := by rw [ha1, hprod, norm_prod]
        _ ≤ ∏ μ ∈ nthRootsFinset p (1 : K), a1 :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hle
        _ = a1 ^ p := by rw [Finset.prod_const, hcard]
    have : a1 ^ p < a1 := pow_lt_self_of_lt_one₀ ha1pos ha1lt hpp.one_lt
    linarith
  have heq : ∀ μ ∈ nthRootsFinset p (1 : K), ‖ζ₂ - μ‖ = a2 := by
    intro μ hμ
    have : ζ₂ - μ = (ζ₂ - 1) + (1 - μ) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (ne_of_gt (lt_of_le_of_lt (hroot μ hμ) hlt)), max_eq_left (le_of_lt (lt_of_le_of_lt (hroot μ hμ) hlt))]
  rw [ha1, hprod, norm_prod, Finset.prod_congr rfl heq, Finset.prod_const, hcard]

end

end AbsoluteGrothendieck.GaussFields.H1
