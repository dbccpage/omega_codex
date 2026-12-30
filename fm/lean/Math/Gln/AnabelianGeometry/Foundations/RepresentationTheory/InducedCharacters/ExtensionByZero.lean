import Mathlib

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix

section
variable {G : Type} [Group G] (H : Subgroup G)
  [DecidablePred (· ∈ H)] {n : Type} [Fintype n] [DecidableEq n] (ρ : H →* Matrix n n ℂ)

noncomputable def SubgroupRepExtendByZero (z : G) : Matrix n n ℂ :=
  if h : z ∈ H then ρ ⟨z, h⟩ else 0

theorem subgroupRepExtendByZero_mul (u w : G) :
    SubgroupRepExtendByZero H ρ u * SubgroupRepExtendByZero H ρ (u⁻¹ * w) =
      if u ∈ H then SubgroupRepExtendByZero H ρ w else 0 := by
  unfold SubgroupRepExtendByZero
  by_cases hu : u ∈ H
  · by_cases hw : w ∈ H
    · have h2 : u⁻¹ * w ∈ H := H.mul_mem (H.inv_mem hu) hw
      rw [dif_pos hu, dif_pos h2, if_pos hu, dif_pos hw, ← map_mul]
      congr 1
      ext; simp
    · have h2 : u⁻¹ * w ∉ H := fun h => hw (by simpa using H.mul_mem hu h)
      rw [dif_pos hu, dif_neg h2, if_pos hu, dif_neg hw, mul_zero]
  · rw [dif_neg hu, if_neg hu, zero_mul]

theorem sum_subgroupRepExtendByZero_mul [Fintype G] (w : G) :
    ∑ u : G, SubgroupRepExtendByZero H ρ u * SubgroupRepExtendByZero H ρ (u⁻¹ * w) =
      (Nat.card H : ℂ) • SubgroupRepExtendByZero H ρ w := by
  simp_rw [subgroupRepExtendByZero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  congr 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end

end GreenBrauerCharacters
end G
end PadicSections
