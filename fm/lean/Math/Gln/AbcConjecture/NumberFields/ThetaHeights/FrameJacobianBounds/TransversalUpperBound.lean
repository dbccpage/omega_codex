module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.UpperBounds
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Derivatives

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private theorem thetaConstant_eq_thetaMoment (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Characteristic g M) :
    thetaConstant M τ c = thetaMoment 0 τ (fun j => ((c.1 j : ℕ) : ℝ) / M)
      fun j => ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  rw [thetaConstant, thetaFunction_eq_levelMoment, levelMoment]
  congr 1
  funext j
  simp

private theorem one_quarter_le_abs {M' x : ℕ} (hM' : 0 < M') (hx : x % (2 * M') = M') (n : ℤ) :
    1 / 4 ≤ |(n : ℝ) + (x : ℝ) / ((4 * M' : ℕ) : ℝ)| := by
  obtain ⟨q, rfl⟩ : ∃ q, x = 2 * M' * q + M' :=
    ⟨x / (2 * M'), by have := Nat.div_add_mod x (2 * M'); omega⟩
  have hM : (0 : ℝ) < M' := by exact_mod_cast hM'
  have key : (n : ℝ) + ((2 * M' * q + M' : ℕ) : ℝ) / ((4 * M' : ℕ) : ℝ) =
      ((4 * n + 2 * q + 1 : ℤ) : ℝ) / 4 := by
    push_cast
    field_simp
    ring
  have h1 : (1 : ℤ) ≤ |4 * n + 2 * (q : ℤ) + 1| := Int.one_le_abs (by omega)
  have h2 : (1 : ℝ) ≤ |((4 * n + 2 * q + 1 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast h1
  rw [key, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

theorem exists_norm_thetaConstant_le (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelSet c τ → ‖thetaConstant M τ‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_thetaMoment_le (0 : Multiset (Fin g)) hc
  refine ⟨max C 0, fun M τ hτ => (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun x => ?_⟩
  rw [thetaConstant_eq_thetaMoment]
  exact (hC τ hτ _ _).trans (le_max_left _ _)

theorem exists_norm_transversalProduct_le (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelSet c τ →
      ∀ σ : Characteristic g 2 → Characteristic g M, IsTransversal σ →
        ‖transversalProduct M τ σ‖ ≤ C * Real.exp (-c' * imTrace τ) := by
  obtain ⟨C₀, hC₀⟩ := exists_norm_thetaConstant_le g hc
  obtain ⟨C₁, c', hc', hC₁⟩ := exists_norm_thetaMoment_le_exp g hc
  set K := max C₀ 1
  refine ⟨C₁ * K ^ Fintype.card (Characteristic g 2), c', hc', fun M hM hdiv τ hτ σ hσ => ?_⟩
  obtain ⟨M', rfl⟩ := hdiv
  have hM' : 0 < M' := by omega
  set s₀ : Characteristic g 2 := (fun _ => 1, fun _ => 0)
  have h₀ : ‖thetaConstant (4 * M') τ (σ s₀)‖ ≤ C₁ * Real.exp (-c' * imTrace τ) := by
    rw [thetaConstant_eq_thetaMoment]
    refine hC₁ τ hτ _ _ fun j n => ?_
    have h := (hσ s₀ j).1
    rw [show ((s₀.1 j : Fin 2) : ℕ) = 1 from rfl, show 4 * M' / 2 = 2 * M' by omega,
      show 4 * M' / 4 = M' by omega, one_mul] at h
    exact one_quarter_le_abs hM' h n
  have h₁ : ∀ s, ‖thetaConstant (4 * M') τ (σ s)‖ ≤ K := fun s =>
    ((norm_le_pi_norm (thetaConstant (4 * M') τ) (σ s)).trans (hC₀ _ τ hτ)).trans (le_max_left _ _)
  have hrest : ∏ s ∈ Finset.univ.erase s₀, ‖thetaConstant (4 * M') τ (σ s)‖ ≤
      K ^ Fintype.card (Characteristic g 2) :=
    calc _ ≤ ∏ _s ∈ Finset.univ.erase s₀, K :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ => h₁ s
      _ = K ^ (Finset.univ.erase s₀).card := Finset.prod_const K
      _ ≤ K ^ Fintype.card (Characteristic g 2) :=
          pow_le_pow_right₀ (le_max_right _ _) (Finset.card_erase_le.trans_eq Finset.card_univ)
  rw [transversalProduct, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
  calc _ ≤ C₁ * Real.exp (-c' * imTrace τ) * K ^ Fintype.card (Characteristic g 2) :=
        mul_le_mul h₀ hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans h₀)
    _ = _ := by ring

end AbcNumberFields.ThetaHeights
