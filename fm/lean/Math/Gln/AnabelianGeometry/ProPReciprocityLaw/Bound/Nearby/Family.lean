import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Nearby.Point

set_option autoImplicit false

open Filter MvPolynomial NumberField

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Nearby

open Approximate

variable {p : ℕ} [Fact p.Prime]

theorem nonempty_presentation_of_mul {K X : Type} [Field K] {io : K →+* ℂ_[p]} {V : Subring ℂ_[p]}
    {H N ρ ρ' : ℕ} {ψ ψ' : Bool → X → ℂ_[p]} {c : ℂ_[p]} (P : Presentation io V H N ρ ψ')
    (hψ : ∀ i x, ψ' i x = c * ψ i x) (hc : c ∈ V) (hρ : ((p : ℝ) ^ ρ')⁻¹ ≤ ‖c‖) :
    Nonempty (Presentation io V H N (ρ + ρ') ψ) :=
  ⟨{ P with
    denominator := P.denominator * c
    denominator_mem := mul_mem P.denominator_mem hc
    le_norm_denominator := by
      rw [pow_add, mul_inv, norm_mul]
      exact mul_le_mul P.le_norm_denominator hρ inv_prime_pow_pos.le (norm_nonneg _)
    mul_basis := fun i x a ha => by rw [← P.mul_basis i x a ha, hψ, mul_assoc P.denominator]
    le_norm_sum := fun i v h0 hv =>
      (inv_prime_pow_le (Nat.le_add_right _ _)).trans (P.le_norm_sum i v h0 hv) }⟩

theorem mul_pow_size_le_of_scale_le {n C : ℕ} {x : Fin n → ℂ_[p]} {A : Approximation x} {Q : ℕ → ℕ}
    (hQ : ∀ᶠ j in A.filter, A.scale j ≤ Q j ^ C) (D k : ℕ) :
    ∀ᶠ j in A.filter, D * (A.size j + 1) ^ k ≤ Q j := by
  filter_upwards [hQ, mul_pow_size_le A (D ^ C) (k * C), A.tendsto_scale.eventually_gt_atTop 1]
    with j h₁ h₂ h₃
  rw [pow_mul, ← mul_pow] at h₂
  exact (Nat.pow_le_pow_iff_left (by rintro rfl; exact h₃.not_ge h₁)).1 (h₂.trans h₁)

theorem tendsto_of_scale_le {n C : ℕ} {x : Fin n → ℂ_[p]} {A : Approximation x} {Q : ℕ → ℕ}
    (hQ : ∀ᶠ j in A.filter, A.scale j ≤ Q j ^ C) : Tendsto Q A.filter atTop :=
  tendsto_atTop.2 fun D => by simpa using mul_pow_size_le_of_scale_le hQ D 0

theorem aeval_mem_subring {σ : Type} {t : σ → ℂ_[p]} {V : Subring ℂ_[p]} (ht : ∀ i, t i ∈ V)
    (P : MvPolynomial σ ℤ) : aeval t P ∈ V :=
  eval₂_mem (fun _ _ => by simp) ht

theorem exists_presentation_point (hP : ExistsPresentation) (n : ℕ) : ∃ a : ℕ, 0 < a ∧
    ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (io : K →+* ℂ_[p])
      (x : Fin n → ℂ_[p]) (A : Approximation x) (Q : ℕ → ℕ) (C M D : ℕ),
      (∀ᶠ j in A.filter, A.scale j ≤ Q j ^ C) → ∀ᶠ j in A.filter, Q j ^ a ≤ A.scale j →
      ∀ (X : Type) [Finite X] (ψ : X → ℂ_[p]) (V : Subring ℂ_[p]), ∀ τ ∈ fixing io (A.point j),
        ∀ b ∈ V, ‖b‖ = 1 → τ b = b → (∀ i, ‖x i‖ ≤ 1 ∧ x i ∈ V) → (∀ y : 𝓞 K, io y ∈ V) →
        (∀ y, HasWeight (A.point j) (M * Q j ^ 8) (b * ψ y) ∧ ψ y ∈ V ∧ τ (ψ y) ∈ V) →
        (conjugates io (A.point j) fun y => b * ψ y).encard ≤ D →
        ∃ H N ρ : ℕ, Q j ^ 4 ≤ H ∧ H ^ 10 * (N + ρ) ≤ A.scale j ^ (A.exponent + a) ∧
          Nonempty (Presentation io V H N ρ fun i y => cond i (τ (ψ y)) (ψ y)) := by
  obtain ⟨a, hP⟩ := hP n
  refine ⟨9 * a + 12, by omega, fun K _ _ p _ io x A Q C M D hQ => ?_⟩
  obtain ⟨E, hE⟩ := exists_denominator A
  have htop := tendsto_of_scale_le hQ
  filter_upwards [hE, encard_conjugates_freePart_le A io, A.isFree,
    ((tendsto_pow_atTop (n := 9) (by omega)).comp htop).eventually (hP K),
    mul_pow_size_le_of_scale_le hQ (M * E) 1, mul_pow_size_le_of_scale_le hQ D n,
    htop.eventually_gt_atTop (n * M), A.tendsto_scale.eventually_ge_atTop 3]
    with j hE hconj hfree hP hME hD hnM h3 hQs X _ ψ V τ hτ b hbV hb hτb hx hio hψ hcard
  have hQ0 : 0 < Q j := by omega
  have hHs : (Q j ^ 9) ^ a ≤ A.scale j := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hQ0 (by omega)).trans hQs
  have hτ' : τ ∈ fixing io (freePart A) :=
    ⟨hτ.1, fun i => by simpa only [A.point_of_mem_free j i i.2] using hτ.2 i⟩
  obtain ⟨q, hq, hw⟩ := hE (M * Q j ^ 8)
  have hqV : aeval (freePart A) q ∈ V := aeval_mem_subring (fun i => (hx _).2) q
  have hτψ y : τ (aeval (freePart A) q * (b * ψ y)) = aeval (freePart A) q * (b * τ (ψ y)) := by
    rw [map_mul, map_mul, hτb, map_aeval_of_mem_fixing hτ']
  obtain ⟨H, ⟨hH, hH'⟩, ⟨P⟩⟩ := hP p io A.free X (freePart A) _
    (fun y => aeval (freePart A) q * (b * ψ y)) V τ hτ' (by simpa using A.free.card_le_univ)
    (algebraicIndependent_freePart A) (isFree_mono hfree hHs le_rfl) (fun i => hx i) hio
    (fun y => ⟨(hw _ (hψ y).1).mono
      (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left (Q j ^ 8) hME)),
      mul_mem hqV (mul_mem hbV (hψ y).2.1), hτψ y ▸ mul_mem hqV (mul_mem hbV (hψ y).2.2)⟩)
    ((hconj _ _ q D hcard).trans (Nat.cast_le.2 (hD.trans (Nat.le_self_pow (by omega) _))))
  refine ⟨H, _, _, (Nat.pow_le_pow_right hQ0 (by omega)).trans hH, ?_,
    nonempty_presentation_of_mul P (fun i y => by cases i <;> simp only [cond, hτψ, mul_assoc])
      (mul_mem hqV hbV) (hq.trans (by rw [norm_mul, hb, mul_one]))⟩
  have hs0 : 0 < A.scale j := by omega
  have hnM' : n * (M * Q j ^ 8) ≤ A.scale j := le_trans
    (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left (Q j ^ 8) hnM.le))
    (hH.trans (hH'.trans hHs))
  calc _ ≤ A.scale j ^ 10 * (A.scale j ^ A.exponent * A.scale j +
          (A.scale j ^ A.exponent * A.scale j + A.scale j ^ A.exponent * A.scale j)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (hH'.trans hHs) _)
          (add_le_add (hHs.trans (Nat.le_mul_of_pos_left _ (by positivity)))
            (add_le_add (Nat.le_mul_of_pos_right _ hs0) (Nat.mul_le_mul_left _ hnM')))
    _ = A.scale j ^ (A.exponent + 11) * 3 := by ring
    _ ≤ A.scale j ^ (A.exponent + 11 + 1) := Nat.mul_le_mul_left _ h3
    _ ≤ _ := Nat.pow_le_pow_right hs0 (by omega)

end MainClauses.AnabelianReciprocity.ProP.Bound.Nearby
