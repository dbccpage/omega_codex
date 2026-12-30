import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.ProRElements
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.TransferNormalSubgroup

namespace PadicSections
namespace G
namespace CharacterTransfer

open MulAction

variable {X : Type} [Group X] [TopologicalSpace X]

theorem openKernelChar_one {r : ℕ} {N₁ : Subgroup X} {ch : X → ZMod r} (h : IsOpenKernelCharOn r N₁ ch) : ch 1 = 0 := by
  have := h.1 1 N₁.one_mem 1 N₁.one_mem
  rw [mul_one] at this
  exact add_eq_left.mp this.symm

theorem openKernelChar_inv {r : ℕ} {N₁ : Subgroup X} {ch : X → ZMod r} (h : IsOpenKernelCharOn r N₁ ch) {u : X}
    (hu : u ∈ N₁) : ch u⁻¹ = - ch u := by
  have := h.1 u hu u⁻¹ (N₁.inv_mem hu)
  rw [mul_inv_cancel, openKernelChar_one h] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

noncomputable def characterHom {r : ℕ} (N N₁ : Subgroup X) (ch : X → ZMod r) (h : IsOpenKernelCharOn r N₁ ch) :
    N₁.subgroupOf N →* Multiplicative (ZMod r) where
  toFun u := Multiplicative.ofAdd (ch ((u : N) : X))
  map_one' := by
    show Multiplicative.ofAdd (ch 1) = 1
    rw [openKernelChar_one h, ofAdd_zero]
  map_mul' u v := by
    show Multiplicative.ofAdd (ch (((u : N) : X) * ((v : N) : X))) = _
    rw [h.1 _ (Subgroup.mem_subgroupOf.1 u.2) _ (Subgroup.mem_subgroupOf.1 v.2), ofAdd_add]

open Classical in
noncomputable def transferCharacterFun {r : ℕ} (N N₁ : Subgroup X) [(N₁.subgroupOf N).FiniteIndex]
    (ch : X → ZMod r) (h : IsOpenKernelCharOn r N₁ ch) (x : X) : ZMod r :=
  if hx : x ∈ N then Multiplicative.toAdd (MonoidHom.transfer (characterHom N N₁ ch h) ⟨x, hx⟩) else 0

variable {r : ℕ} {N N₁ : Subgroup X} [(N₁.subgroupOf N).FiniteIndex] {ch : X → ZMod r}
  (h : IsOpenKernelCharOn r N₁ ch)

include h in
theorem transferCharacterFun_mul {x y : X} (hx : x ∈ N) (hy : y ∈ N) :
    transferCharacterFun N N₁ ch h (x * y) = transferCharacterFun N N₁ ch h x + transferCharacterFun N N₁ ch h y := by
  unfold transferCharacterFun
  rw [dif_pos (N.mul_mem hx hy), dif_pos hx, dif_pos hy]
  have : (⟨x * y, N.mul_mem hx hy⟩ : N) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
  rw [this, map_mul, toAdd_mul]

end CharacterTransfer
end G
end PadicSections
