import Mathlib

namespace AbsoluteGrothendieck.W71.Pn
noncomputable section

theorem coboundary_of_vanishes_on_finite_index_normal {G K : Type*} [Group G] [Field K] [CharZero K] (ρ : G →* RingAut K) (N : Subgroup G) [N.Normal]
    [Finite (G ⧸ N)] (φ : G → K) (hφ : ∀ σ τ, φ (σ * τ) = φ σ + ρ σ (φ τ)) (hN : ∀ n ∈ N, φ n = 0) :
    ∃ y : K, ∀ σ, φ σ = ρ σ y - y := by
  classical
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite _
  have hconst : ∀ a b : G, a⁻¹ * b ∈ N → φ a = φ b := by
    intro a b hab
    have := hφ a (a⁻¹ * b)
    rw [mul_inv_cancel_left, hN _ hab, map_zero, add_zero] at this
    exact this.symm
  let Φ : G ⧸ N → K := Quotient.lift φ fun a b hab => hconst a b (QuotientGroup.leftRel_apply.mp hab)
  have hΦ : ∀ a : G, Φ (a : G ⧸ N) = φ a := fun a => rfl
  set S : K := ∑ q : G ⧸ N, Φ q with hS
  set n : K := (Fintype.card (G ⧸ N) : K) with hn
  have hn0 : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨-S / n, fun σ => ?_⟩
  have hperm : ∑ q : G ⧸ N, Φ (σ • q) = S :=
    Fintype.sum_equiv (MulAction.toPerm σ) _ _ (fun q => rfl)
  have hsum : ∑ q : G ⧸ N, Φ (σ • q) = n * φ σ + ρ σ S := by
    rw [hS, map_sum, hn, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    induction q using QuotientGroup.induction_on with
    | H a =>
      rw [MulAction.Quotient.smul_coe, hΦ, hΦ, smul_eq_mul, hφ]
  rw [hperm] at hsum
  have h2 : φ σ = (S - ρ σ S) / n := by
    rw [eq_div_iff hn0]
    linear_combination -hsum
  rw [map_div₀, map_neg, map_natCast, h2, hn]
  ring

end
end AbsoluteGrothendieck.W71.Pn
