import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.TransferSum

namespace PadicSections
namespace G
namespace CharacterTransferOpenKernel

open CharacterTransfer CharacterTransferSum

variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
variable {r : ℕ} {N N₁ : Subgroup X} [(N₁.subgroupOf N).FiniteIndex] {ch : X → ZMod r}
  (h : IsOpenKernelCharOn r N₁ ch)

include h in
theorem isOpen_ker_transferCharacterFun [hN₁ : N₁.Normal] (hN₁o : IsOpen (N₁ : Set X)) (hle : N₁ ≤ N) :
    IsOpen {x | x ∈ N ∧ transferCharacterFun N N₁ ch h x = 0} := by
  classical
  have : Finite (N ⧸ N₁.subgroupOf N) := Subgroup.finite_quotient_of_finiteIndex
  set Kc : Set X := {u | u ∈ N₁ ∧ ch u = 0} with hKcd
  have hKc : IsOpen Kc := h.2
  have hKn : ∀ n ∈ N₁, ∀ u ∈ Kc, n * u * n⁻¹ ∈ Kc := by
    intro n hn u ⟨hu, hu0⟩
    refine ⟨hN₁.conj_mem u hu n, ?_⟩
    rw [h.1 _ (N₁.mul_mem hn hu) _ (N₁.inv_mem hn), h.1 _ hn _ hu, hu0, openKernelChar_inv h hn]
    ring
  set T : Set X := (N₁ : Set X) ∩ ⋂ q : N ⧸ N₁.subgroupOf N,
    (fun k => ((q.out : N) : X)⁻¹ * k * ((q.out : N) : X)) ⁻¹' Kc with hTd
  have hT : IsOpen T := hN₁o.inter (isOpen_iInter_of_finite fun q =>
    hKc.preimage ((continuous_const.mul continuous_id).mul continuous_const))
  have hzero : ∀ k ∈ T, transferCharacterFun N N₁ ch h k = 0 := by
    intro k hk
    obtain ⟨ι, _, δ, hδN, -, -, hsum⟩ := transferCharacterFun_eq_sum h hle hk.1
    rw [hsum]
    apply Finset.sum_eq_zero
    intro i _
    set q : N ⧸ N₁.subgroupOf N := QuotientGroup.mk ⟨δ i, hδN i⟩
    have hq : (q.out : N)⁻¹ * ⟨δ i, hδN i⟩ ∈ N₁.subgroupOf N :=
      QuotientGroup.eq.1 (QuotientGroup.out_eq' q)
    have hn₀ : ((q.out : N) : X)⁻¹ * δ i ∈ N₁ := Subgroup.mem_subgroupOf.1 hq
    have hk' : ((q.out : N) : X)⁻¹ * k * ((q.out : N) : X) ∈ Kc := Set.mem_iInter.1 hk.2 q
    have he : (δ i)⁻¹ * k * δ i = (((q.out : N) : X)⁻¹ * δ i)⁻¹ *
        (((q.out : N) : X)⁻¹ * k * ((q.out : N) : X)) * (((q.out : N) : X)⁻¹ * δ i)⁻¹⁻¹ := by
      group
    rw [he]
    exact (hKn _ (N₁.inv_mem hn₀) _ hk').2
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨hxN, hx0⟩
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' T, ?_, hT.preimage (continuous_const.mul continuous_id), ?_⟩
  · intro y hy
    have hyT : x⁻¹ * y ∈ T := hy
    have hkN : x⁻¹ * y ∈ N := hle hyT.1
    have hyx : y = x * (x⁻¹ * y) := by group
    refine ⟨by rw [hyx]; exact N.mul_mem hxN hkN, ?_⟩
    show transferCharacterFun N N₁ ch h y = 0
    rw [hyx, transferCharacterFun_mul h hxN hkN, hx0, hzero _ hyT, add_zero]
  · show x⁻¹ * x ∈ T
    rw [inv_mul_cancel]
    refine ⟨N₁.one_mem, Set.mem_iInter.2 fun q => ?_⟩
    show ((q.out : N) : X)⁻¹ * 1 * ((q.out : N) : X) ∈ Kc
    rw [mul_one, inv_mul_cancel]
    exact ⟨N₁.one_mem, openKernelChar_one h⟩

end CharacterTransferOpenKernel
end G
end PadicSections
