import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ExponentRemoval

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.RecurrencesAndSeparation

namespace GeneralLinearForms.Proofs₂.GammaLimitFunction

theorem shf_eq_sum_support (P : ℂ[X]) (a : ℕ → ℂ) (j : ℕ) : auxiliaryTransform P a j = ∑ r ∈ P.support, P.coeff r * a (j + r) := rfl

theorem shf_eq_sum_range_of_natDegree_lt (P : ℂ[X]) (a : ℕ → ℂ) (j N : ℕ) (hN : P.natDegree < N) : auxiliaryTransform P a j = ∑ r ∈ Finset.range N, P.coeff r * a (j + r) := by
  unfold auxiliaryTransform
  rw [Polynomial.sum_over_range' _ (by simp) N hN]

theorem shf_mul_X_sub_C (P : ℂ[X]) (ρ : ℂ) (a : ℕ → ℂ) (j : ℕ) : auxiliaryTransform (P * (X - C ρ)) a j = auxiliaryTransform P a (j + 1) - ρ * auxiliaryTransform P a j := by
  have hd : (P * (X - C ρ)).natDegree < P.natDegree + 2 := by
    have h1 := Polynomial.natDegree_mul_le (p := P) (q := X - C ρ)
    have h2 : (X - C ρ).natDegree = 1 := Polynomial.natDegree_X_sub_C ρ
    omega
  rw [shf_eq_sum_range_of_natDegree_lt _ a j (P.natDegree + 2) hd, shf_eq_sum_range_of_natDegree_lt P a (j + 1) (P.natDegree + 1) (by omega), shf_eq_sum_range_of_natDegree_lt P a j (P.natDegree + 2) (by omega)]
  rw [Finset.sum_range_succ' _ (P.natDegree + 1), Finset.mul_sum, Finset.sum_range_succ' (fun r => ρ * (P.coeff r * a (j + r))) (P.natDegree + 1)]
  have e : ∀ r, (P * (X - C ρ)).coeff (r + 1) = P.coeff r - ρ * P.coeff (r + 1) := by
    intro r; rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]; ring
  have e0 : (P * (X - C ρ)).coeff 0 = -(ρ * P.coeff 0) := by
    rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]; simp; ring
  simp only [e, e0]
  rw [sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
  have : ∀ r, (P.coeff r - ρ * P.coeff (r + 1)) * a (j + (r + 1)) = P.coeff r * a (j + 1 + r) - ρ * (P.coeff (r + 1) * a (j + (r + 1))) := by
    intro r; rw [show j + 1 + r = j + (r + 1) by ring]; ring
  simp only [this]
  ring

variable {G : Type}

theorem exF (b : G → ℕ → ℂ) (ρ : ℂ) (hρ : ρ ≠ 0) (h : ∀ g, ∃ k₀, ∀ j ≥ k₀, b g (j + 1) - ρ * b g j = 0) :
    ∃ F' : G → ℂ, ∀ g, ∃ k₀, ∀ j ≥ k₀, b g j = ρ ^ j * F' g := by
  choose K hK using h
  refine ⟨fun g => (ρ ^ K g)⁻¹ * b g (K g), fun g => ⟨K g, fun j hj => ?_⟩⟩
  induction j, hj using Nat.le_induction with
  | base => rw [mul_inv_cancel_left₀ (pow_ne_zero _ hρ)]
  | succ j hj ih =>
    have := hK g j hj
    rw [sub_eq_zero] at this
    rw [this, ih, pow_succ]; ring

def IsEventualValue (P : ℂ[X]) (ρ : ℂ) (a : G → ℕ → ℂ) (F' : G → ℂ) : Prop := ∀ g, ∃ k₀, ∀ j ≥ k₀, auxiliaryTransform P (a g) j = ρ ^ j * F' g

theorem tr {P : ℂ[X]} {ρ : ℂ} {a : G → ℕ → ℂ} {F' : G → ℂ} (hρ : ρ ≠ 0) (hL : IsEventualValue P ρ a F') {ι : Type} (s : Finset ι) (c : ι → ℂ) (gs : ι → G)
    (h : ∃ j₀, ∀ j ≥ j₀, ∑ x ∈ s, c x * a (gs x) j = 0) : ∑ x ∈ s, c x * F' (gs x) = 0 := by
  obtain ⟨j₀, h0⟩ := h
  choose K hK using hL
  obtain ⟨M, hM⟩ := (s.image fun x => K (gs x)).exists_le
  have h1 : ∑ x ∈ s, c x * auxiliaryTransform P (a (gs x)) (max j₀ M) = 0 := by
    simp only [shf_eq_sum_support, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    have := h0 (max j₀ M + r) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
    calc ∑ x ∈ s, c x * (P.coeff r * a (gs x) (max j₀ M + r)) = P.coeff r * ∑ x ∈ s, c x * a (gs x) (max j₀ M + r) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      _ = 0 := by rw [this, mul_zero]
  have h2 : ρ ^ (max j₀ M) * ∑ x ∈ s, c x * F' (gs x) = 0 := by
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hK (gs x) _ (le_trans (hM _ (Finset.mem_image_of_mem _ hx)) (le_max_right _ _))]; ring
  exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hρ)

theorem tr2 {P : ℂ[X]} {ρ : ℂ} {a : G → ℕ → ℂ} {F' : G → ℂ} (hρ : ρ ≠ 0) (hL : IsEventualValue P ρ a F') (g g' : G) (z : ℂ)
    (h : ∃ j₀, ∀ j ≥ j₀, a g' j = z * a g j) : F' g' = z * F' g := by
  have := tr hρ hL (Finset.univ : Finset (Fin 2)) ![1, -z] ![g', g] (by
    obtain ⟨j₀, h0⟩ := h
    exact ⟨j₀, fun j hj => by simp [Fin.sum_univ_two, h0 j hj]⟩)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  simp at this
  linear_combination this

theorem sh {P : ℂ[X]} {ρ : ℂ} {a : G → ℕ → ℂ} {F' : G → ℂ} (hρ : ρ ≠ 0) (hL : IsEventualValue P ρ a F') (g g' : G)
    (h : ∀ j, a g' j = a g (j + 1)) : F' g' = ρ * F' g := by
  obtain ⟨K, hK⟩ := hL g
  obtain ⟨K', hK'⟩ := hL g'
  have h1 := hK (max K K' + 1) (le_trans (le_max_left _ _) (Nat.le_succ _))
  have h2 := hK' (max K K') (le_max_right _ _)
  have e : auxiliaryTransform P (a g') (max K K') = auxiliaryTransform P (a g) (max K K' + 1) := by
    simp only [shf_eq_sum_support, h]
    exact Finset.sum_congr rfl fun r _ => by rw [add_right_comm]
  rw [e, h1, pow_succ] at h2
  have hp := pow_ne_zero (max K K') hρ
  have : ρ ^ max K K' * (ρ * F' g) = ρ ^ max K K' * F' g' := by rw [← h2]; ring
  exact (mul_left_cancel₀ hp this).symm

end GeneralLinearForms.Proofs₂.GammaLimitFunction
