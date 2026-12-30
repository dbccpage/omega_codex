import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Statement

namespace PadicSections
namespace G

private theorem character_ext_closure {l : ℕ} {F : Type} [Group F] (S : Finset F)
    (χ₁ χ₂ : (Subgroup.closure (S : Set F)) →* Multiplicative (ZMod l))
    (h : ∀ s (hs : s ∈ S), χ₁ ⟨s, Subgroup.subset_closure hs⟩ = χ₂ ⟨s, Subgroup.subset_closure hs⟩) :
    χ₁ = χ₂ := by
  refine MonoidHom.ext fun ⟨x, hx⟩ => ?_
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => exact (map_one χ₁).trans (map_one χ₂).symm
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, Subgroup.mul_mem _ hx hy⟩ : Subgroup.closure (S : Set F)) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e, map_mul, map_mul, ihx, ihy]
  | inv x hx ihx =>
    have e : (⟨x⁻¹, Subgroup.inv_mem _ hx⟩ : Subgroup.closure (S : Set F)) = (⟨x, hx⟩)⁻¹ := rfl
    rw [e, map_inv, map_inv, ihx]

theorem cgA1Count_holds : PadicSections.G.CharacterCardLePowGenerators := by
  intro l F _ hl K S hK
  subst hK
  have : NeZero l := ⟨hl.ne_zero⟩
  let f : ((Subgroup.closure (S : Set F)) →* Multiplicative (ZMod l)) →
      ({x // x ∈ S} → Multiplicative (ZMod l)) :=
    fun χ s => χ ⟨s.1, Subgroup.subset_closure s.2⟩
  have hf : Function.Injective f := by
    intro χ₁ χ₂ e
    apply character_ext_closure S χ₁ χ₂
    intro s hs
    exact congrFun e ⟨s, hs⟩
  refine ⟨Finite.of_injective f hf, ?_⟩
  refine (Nat.card_le_card_of_injective f hf).trans (le_of_eq ?_)
  rw [Nat.card_fun]
  have h1 : Nat.card (Multiplicative (ZMod l)) = l := by
    simp
  have h2 : Nat.card {x // x ∈ S} = S.card := by
    simp
  rw [h1, h2]

end G
end PadicSections
