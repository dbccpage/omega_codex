import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Polynomials.LagrangeWeights

open Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PartialFractionsVieta
open GeneralLinearForms.EigenvectorFromZeros

theorem w_inv {M : ℕ} (γ : Fin (M + 1) → ℂ) (h0 : ∀ j, γ j ≠ 0) (j : Fin (M + 1)) :
    w (fun i => (γ i)⁻¹) j = (-1) ^ M * w γ j * γ j ^ M * ∏ i ∈ Finset.univ.erase j, γ i := by
  have hc : (Finset.univ.erase j).card = M := by simp [Finset.card_erase_of_mem]
  have e : ∏ i ∈ Finset.univ.erase j, ((γ j)⁻¹ - (γ i)⁻¹)
      = ∏ i ∈ Finset.univ.erase j, ((-1) * (γ j)⁻¹ * ((γ j - γ i) * (γ i)⁻¹)) := by
    apply Finset.prod_congr rfl
    intro i _
    have := h0 i
    have := h0 j
    field_simp
    ring
  simp only [w]
  rw [e, Finset.prod_mul_distrib, Finset.prod_const, hc, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    mul_pow, mul_inv, mul_inv, mul_inv, inv_inv, inv_pow, inv_inv, ← inv_pow]
  norm_num
  ring

theorem main : PartialFractionExpansions := by
  intro m γ hm hγ h0
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  have hγ' : Function.Injective fun j => (γ j)⁻¹ := fun a b h => hγ (inv_injective h)
  refine ⟨fun j => w γ j * γ j ^ M, ?_, ?_, ?_⟩
  · intro n
    rw [hs_sum γ hγ]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro n
    rw [hs_sum _ hγ', Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hP : ∏ i ∈ Finset.univ.erase j, γ i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h0 i
    have hj := h0 j
    have ha : (-1 : ℂ) ^ M * (-1) ^ M = 1 := by rw [← mul_pow]; simp
    rw [w_inv γ h0, ← Finset.mul_prod_erase Finset.univ γ (Finset.mem_univ j),
      show n + (M + 1) = n + M + 1 by omega, pow_succ ((γ j)⁻¹) (n + M), pow_succ (-1 : ℂ) M]
    generalize (-1 : ℂ) ^ M = a at ha ⊢
    generalize (γ j)⁻¹ ^ (n + M) = I
    generalize ∏ i ∈ Finset.univ.erase j, γ i = P at hP ⊢
    have : a * -1 / (γ j * P) * (a * w γ j * γ j ^ M * P * I) = (a * a) * (-(w γ j * γ j ^ M * (I * (γ j)⁻¹))) := by
      field_simp
    rw [this, ha, one_mul]
  · intro r hr hrM
    have e : ∀ j ∈ Finset.univ, w γ j * γ j ^ M * (γ j)⁻¹ ^ r = w γ j * γ j ^ (M - r) := by
      intro j _
      have hp : γ j ^ M = γ j ^ (M - r) * γ j ^ r := by rw [← pow_add]; congr 1; omega
      rw [hp, mul_assoc, mul_assoc, ← mul_pow, mul_inv_cancel₀ (h0 j), one_pow, mul_one]
    rw [Finset.sum_congr rfl e, lag γ hγ _ (Nat.sub_le _ _), if_neg (by omega)]

end GeneralLinearForms.Proofs₂.PartialFractionsVieta
