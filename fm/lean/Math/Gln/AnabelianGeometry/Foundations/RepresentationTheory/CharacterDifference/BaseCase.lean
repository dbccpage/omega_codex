import Mathlib

namespace PadicSections
namespace G

open Module

theorem sum_char_eq {Γ V W : Type} [Group Γ] [Fintype Γ] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ Γ V) (σ : Representation ℂ Γ W) :
    ∑ g, σ.character g * ρ.character g⁻¹ =
      (Nat.card Γ : ℂ) * (finrank ℂ (Representation.IntertwiningMap ρ σ) : ℂ) := by
  have hc : (Nat.card Γ : ℂ) ≠ 0 := by
    have : 0 < Nat.card Γ := Nat.card_pos
    exact_mod_cast this.ne'
  have : Invertible (Nat.card Γ : ℂ) := invertibleOfNonzero hc
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank, mul_inv_cancel_left₀ hc]

theorem finrank_eq_of_character_sub_norm_one {Γ V₁ V₂ : Type} [Group Γ] [Fintype Γ] [AddCommGroup V₁] [Module ℂ V₁]
    [FiniteDimensional ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    (ρ₁ : Representation ℂ Γ V₁) (ρ₂ : Representation ℂ Γ V₂)
    (h0 : ∀ f : Representation.IntertwiningMap ρ₁ ρ₂, f = 0)
    (hn : ∑ g, (ρ₁.character g - ρ₂.character g) * (ρ₁.character g⁻¹ - ρ₂.character g⁻¹) =
      (Nat.card Γ : ℂ))
    (h1 : ρ₁.character 1 - ρ₂.character 1 = 1) :
    finrank ℂ V₂ = 0 ∧ finrank ℂ V₁ = 1 := by
  have hc : (Nat.card Γ : ℂ) ≠ 0 := by
    have : 0 < Nat.card Γ := Nat.card_pos
    exact_mod_cast this.ne'
  have hsub : Subsingleton (Representation.IntertwiningMap ρ₁ ρ₂) :=
    ⟨fun a b => by rw [h0 a, h0 b]⟩
  have d12 : finrank ℂ (Representation.IntertwiningMap ρ₁ ρ₂) = 0 :=
    Module.finrank_zero_of_subsingleton
  have s21 : ∑ g, ρ₂.character g * ρ₁.character g⁻¹ = 0 := by
    rw [sum_char_eq, d12]; simp
  have s12 : ∑ g, ρ₁.character g * ρ₂.character g⁻¹ = 0 := by
    rw [← s21]
    refine Fintype.sum_equiv (Equiv.inv Γ) _ _ fun g => ?_
    simp [mul_comm]
  have expand : ∑ g, (ρ₁.character g - ρ₂.character g) * (ρ₁.character g⁻¹ - ρ₂.character g⁻¹) =
      ∑ g, ρ₁.character g * ρ₁.character g⁻¹ - ∑ g, ρ₁.character g * ρ₂.character g⁻¹ -
      ∑ g, ρ₂.character g * ρ₁.character g⁻¹ + ∑ g, ρ₂.character g * ρ₂.character g⁻¹ := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  rw [expand, s12, s21, sum_char_eq, sum_char_eq] at hn
  have hd : (finrank ℂ (Representation.IntertwiningMap ρ₁ ρ₁) : ℂ) +
      finrank ℂ (Representation.IntertwiningMap ρ₂ ρ₂) = 1 := by
    apply mul_left_cancel₀ hc
    linear_combination hn
  have hd' : finrank ℂ (Representation.IntertwiningMap ρ₁ ρ₁) +
      finrank ℂ (Representation.IntertwiningMap ρ₂ ρ₂) = 1 := by exact_mod_cast hd
  have hdim : (finrank ℂ V₁ : ℂ) = finrank ℂ V₂ + 1 := by
    rw [Representation.char_one, Representation.char_one] at h1
    linear_combination h1
  have hdim' : finrank ℂ V₁ = finrank ℂ V₂ + 1 := by exact_mod_cast hdim
  have hV1 : Nontrivial V₁ := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  have hid : Representation.IntertwiningMap.id ρ₁ ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V₁)
    have := congrArg (fun f : Representation.IntertwiningMap ρ₁ ρ₁ => f v) h
    simp at this
    exact hv this
  have hpos : 0 < finrank ℂ (Representation.IntertwiningMap ρ₁ ρ₁) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hid⟩
  have d22 : finrank ℂ (Representation.IntertwiningMap ρ₂ ρ₂) = 0 := by omega
  have hs2 : Subsingleton (Representation.IntertwiningMap ρ₂ ρ₂) :=
    Module.finrank_zero_iff.mp d22
  have hV2 : Subsingleton V₂ := by
    refine ⟨fun a b => ?_⟩
    have := congrArg (fun f : Representation.IntertwiningMap ρ₂ ρ₂ => f (a - b))
      (Subsingleton.elim (Representation.IntertwiningMap.id ρ₂) 0)
    simp at this
    exact sub_eq_zero.mp this
  have : finrank ℂ V₂ = 0 := Module.finrank_zero_of_subsingleton
  exact ⟨this, by omega⟩

end G
end PadicSections
