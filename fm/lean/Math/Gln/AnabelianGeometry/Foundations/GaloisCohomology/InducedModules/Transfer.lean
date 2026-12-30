import Mathlib

namespace PadicSections
namespace G
namespace TransferViaSection

open Subgroup Subgroup.leftTransversals

variable {G : Type} [Group G] {A : Type} [CommGroup A]

theorem sec_mem (H : Subgroup G) (σ : G ⧸ H → G) (hσ : ∀ q, (σ q : G ⧸ H) = q) (g : G)
    (q : G ⧸ H) : (σ q)⁻¹ * g * σ (g⁻¹ • q) ∈ H := by
  have h1 : ((g * σ (g⁻¹ • q) : G) : G ⧸ H) = q := by
    change ((g • σ (g⁻¹ • q) : G) : G ⧸ H) = q
    rw [← MulAction.Quotient.smul_mk, hσ, smul_inv_smul]
  have h2 : ((σ q : G) : G ⧸ H) = ((g * σ (g⁻¹ • q) : G) : G ⧸ H) := by rw [h1, hσ]
  rw [mul_assoc]
  exact QuotientGroup.eq.mp h2

theorem transfer_sec (H : Subgroup G) [H.FiniteIndex] [Fintype (G ⧸ H)] (ϕ : H →* A)
    (σ : G ⧸ H → G) (hσ : ∀ q, (σ q : G ⧸ H) = q) (g : G) :
    MonoidHom.transfer ϕ g = ∏ q : G ⧸ H, ϕ ⟨(σ q)⁻¹ * g * σ (g⁻¹ • q), sec_mem H σ hσ g q⟩ := by
  let T : H.LeftTransversal := ⟨Set.range σ, isComplement_range_left hσ⟩
  rw [MonoidHom.transfer_def ϕ T g, diff]
  congr 1
  · congr; exact Subsingleton.elim _ _
  · funext q
    congr 1
    apply Subtype.ext
    simp only
    rw [smul_apply_eq_smul_apply_inv_smul, IsComplement.leftQuotientEquiv_apply hσ, IsComplement.leftQuotientEquiv_apply hσ,
      smul_eq_mul, mul_assoc]


theorem transfer_trans {K H : Subgroup G} (hKH : K ≤ H) [K.FiniteIndex] [H.FiniteIndex]
    [(K.subgroupOf H).FiniteIndex] (ϕ : K →* A) (g : G) :
    MonoidHom.transfer ϕ g =
      MonoidHom.transfer (MonoidHom.transfer (ϕ.comp (subgroupOfEquivOfLe hKH).toMonoidHom)) g := by
  classical
  let _ := H.fintypeQuotientOfFiniteIndex
  let _ := K.fintypeQuotientOfFiniteIndex
  let _ := (K.subgroupOf H).fintypeQuotientOfFiniteIndex
  let e := quotientEquivProdOfLE hKH
  let s : G ⧸ H → G := Quotient.out
  let t : H ⧸ K.subgroupOf H → H := Quotient.out
  have hs : ∀ q, (s q : G ⧸ H) = q := fun q => Quotient.out_eq' q
  have ht : ∀ p, (t p : H ⧸ K.subgroupOf H) = p := fun p => Quotient.out_eq' p
  have hsymm0 : ∀ q (b : H), e.symm (q, (b : H ⧸ K.subgroupOf H)) = ((s q * b : G) : G ⧸ K) :=
    fun q b => rfl
  have hsymm : ∀ x, e.symm x = ((s x.1 * (t x.2 : G) : G) : G ⧸ K) := fun x => by
    rw [← hsymm0, ht]
  let u : G ⧸ K → G := fun r => s (e r).1 * t (e r).2
  have hu : ∀ r, (u r : G ⧸ K) = r := fun r => by
    show ((s (e r).1 * (t (e r).2 : G) : G) : G ⧸ K) = r
    rw [← hsymm, Equiv.symm_apply_apply]
  have hmv : ∀ q p, e (g⁻¹ • e.symm (q, p)) =
      (g⁻¹ • q, (⟨_, sec_mem H s hs g q⟩ : H)⁻¹ • p) := by
    intro q p
    apply e.symm.injective
    rw [Equiv.symm_apply_apply, hsymm, hsymm, MulAction.Quotient.smul_mk]
    apply QuotientGroup.eq.mpr
    set h : H := ⟨_, sec_mem H s hs g q⟩ with hh
    have key : (h⁻¹ * t p)⁻¹ * t (h⁻¹ • p) ∈ K.subgroupOf H := by
      apply QuotientGroup.eq.mp
      rw [ht]
      change ((h⁻¹ • t p : H) : H ⧸ K.subgroupOf H) = _
      rw [← MulAction.Quotient.smul_mk, ht]
    rw [mem_subgroupOf] at key
    convert key using 1
    simp only [hh, Subgroup.coe_mul, Subgroup.coe_inv, smul_eq_mul]
    group
  rw [transfer_sec K ϕ u hu g, transfer_sec H _ s hs g, ← e.symm.prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [transfer_sec (K.subgroupOf H) _ t ht]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  congr 1
  apply Subtype.ext
  have hc : ∀ x : K.subgroupOf H, ((subgroupOfEquivOfLe hKH x : K) : G) = ((x : H) : G) :=
    fun _ => rfl
  simp only [u, hmv, Equiv.apply_symm_apply, hc, Subgroup.coe_mul, Subgroup.coe_inv]
  group

end TransferViaSection
end G
end PadicSections
