import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.TransferCharacter

namespace PadicSections
namespace G
namespace CharacterTransferSum

open MulAction CharacterTransfer

variable {X : Type} [Group X] [TopologicalSpace X]
variable {r : ℕ} {N N₁ : Subgroup X} [(N₁.subgroupOf N).FiniteIndex] {ch : X → ZMod r}
  (h : IsOpenKernelCharOn r N₁ ch)

include h in
theorem transferCharacterFun_eq_sum [hN₁ : N₁.Normal] (hle : N₁ ≤ N) {y : X} (hy : y ∈ N₁) :
    ∃ (ι : Type) (_ : Fintype ι) (δ : ι → X), (∀ i, δ i ∈ N) ∧ (∃ i, δ i ∈ N₁) ∧
      Nat.card ι ≤ N₁.relIndex N ∧ transferCharacterFun N N₁ ch h y = ∑ i, ch ((δ i)⁻¹ * y * δ i) := by
  classical
  have hyN := hle hy
  have : (N₁.subgroupOf N).Normal := Subgroup.Normal.subgroupOf hN₁ N
  set g : N := ⟨y, hyN⟩
  have hg : g ∈ N₁.subgroupOf N := Subgroup.mem_subgroupOf.2 hy
  have : Finite (N ⧸ N₁.subgroupOf N) := Subgroup.finite_quotient_of_finiteIndex
  let ι := Quotient (orbitRel (Subgroup.zpowers g) (N ⧸ N₁.subgroupOf N))
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨ι, inferInstance, fun q => ((q.out.out : N) : X), fun q => (q.out.out).2,
    ⟨Quotient.mk _ 1, ?_⟩, ?_, ?_⟩
  · show (((Quotient.mk (orbitRel (Subgroup.zpowers g) (N ⧸ N₁.subgroupOf N)) 1).out.out : N) : X)
      ∈ N₁
    rw [TransferNormalSubgroup.out_one hg]
    have h1 : ((1 : N ⧸ N₁.subgroupOf N).out : N) ∈ N₁.subgroupOf N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.out_eq']
    exact Subgroup.mem_subgroupOf.1 h1
  · exact Nat.card_le_card_of_surjective (Quotient.mk _) Quotient.mk_surjective
  · unfold transferCharacterFun
    rw [dif_pos hyN, TransferNormalSubgroup.transfer_normal _ g hg, toAdd_prod]
    rfl

end CharacterTransferSum
end G
end PadicSections
