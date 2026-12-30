import Mathlib

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open MulAction in
theorem card_conj_mem_sylow_eq_card_mul_not_dvd {C : Type} [Group C] [Finite C] (q : ℕ) [hq : Fact q.Prime]
    (P : Sylow q C) (u : C) (j : ℕ) (hu : u ^ (q ^ j) = 1) :
    ∃ F : ℕ, Nat.card {c : C // c⁻¹ * u * c ∈ (P : Subgroup C)} = Nat.card (P : Subgroup C) * F ∧
      ¬ q ∣ F := by
  classical
  let Q : Subgroup C := Subgroup.zpowers u
  have hQ : IsPGroup q Q := by
    have h1 : orderOf u ∣ q ^ j := orderOf_dvd_of_pow_eq_one hu
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hq.out).1 h1
    exact IsPGroup.of_card (n := i) (by rw [Nat.card_zpowers]; exact hi)
  let α := C ⧸ (P : Subgroup C)
  have hmod := hQ.card_modEq_card_fixedPoints α
  refine ⟨Nat.card (fixedPoints Q α), ?_, ?_⟩
  · have hfix : ∀ c : C, ((c : α) ∈ fixedPoints Q α) ↔ c⁻¹ * u * c ∈ (P : Subgroup C) := by
      intro c
      rw [mem_fixedPoints]
      constructor
      · intro h
        have h2 := h ⟨u, Subgroup.mem_zpowers u⟩
        have h3 : ((u * c : C) : α) = (c : α) := h2
        rw [QuotientGroup.eq] at h3
        have h4 : (u * c)⁻¹ * c = (c⁻¹ * u * c)⁻¹ := by group
        rw [h4] at h3
        exact (Subgroup.inv_mem_iff _).1 h3
      · intro h g
        obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 g.2
        have h3 : ((g : C) * c : α) = (c : α) := by
          rw [QuotientGroup.eq, ← hi]
          have h4 : (u ^ i * c)⁻¹ * c = ((c⁻¹ * u * c) ^ i)⁻¹ := by
            rw [show c⁻¹ * u * c = c⁻¹ * u * c⁻¹⁻¹ by rw [inv_inv], conj_zpow]; group
          rw [h4]
          exact (Subgroup.inv_mem_iff _).2 (Subgroup.zpow_mem _ h i)
        exact h3
    let e1 : {c : C // c⁻¹ * u * c ∈ (P : Subgroup C)} ≃
        {x : α × (P : Subgroup C) // x.1 ∈ fixedPoints Q α} :=
      Equiv.subtypeEquiv (Subgroup.groupEquivQuotientProdSubgroup (s := (P : Subgroup C)))
        (fun c => by
          rw [← hfix c]
          rfl)
    rw [Nat.card_congr (e1.trans (Equiv.prodSubtypeFstEquivSubtypeProd
      (p := fun a : α => a ∈ fixedPoints Q α))), Nat.card_prod, mul_comm]
  · intro hF
    have hidx : ¬ q ∣ (P : Subgroup C).index := P.not_dvd_index
    apply hidx
    have h1 : Nat.card α = (P : Subgroup C).index := rfl
    rw [← h1, Nat.dvd_iff_mod_eq_zero, hmod, ← Nat.dvd_iff_mod_eq_zero]
    exact hF

end GreenBrauerCharacters
end G
end PadicSections
