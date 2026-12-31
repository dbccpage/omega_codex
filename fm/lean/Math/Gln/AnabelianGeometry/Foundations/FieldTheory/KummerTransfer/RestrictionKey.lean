import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace GaloisKeyTransferCosetRestriction

open IntermediateField

variable {L T : Type} [Field L] [Field T] [Algebra L T]

@[instance_reducible]
def alg {H₁ H : Subgroup (T ≃ₐ[L] T)} (h1 : H₁ ≤ H) : Algebra (fixedField H) (fixedField H₁) :=
  (IntermediateField.inclusion (IntermediateField.fixedField_antitone h1)).toRingHom.toAlgebra

theorem maps {H₁ H : Subgroup (T ≃ₐ[L] T)} (h1 : H₁ ≤ H) (hN : (H₁.subgroupOf H).Normal) (t : H)
    {x : T} (hx : x ∈ fixedField H₁) : (t : T ≃ₐ[L] T) x ∈ fixedField H₁ := by
  rw [mem_fixedField_iff] at hx ⊢
  intro s hs
  have hm := hN.conj_mem (⟨s, h1 hs⟩ : H) (by rw [Subgroup.mem_subgroupOf]; exact hs) t⁻¹
  rw [Subgroup.mem_subgroupOf] at hm
  have h2 := hx _ hm
  simp only [inv_inv, Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply] at h2
  have h3 := congrArg (t : T ≃ₐ[L] T) h2
  rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at h3
  exact h3

def res {H₁ H : Subgroup (T ≃ₐ[L] T)} (h1 : H₁ ≤ H) (hN : (H₁.subgroupOf H).Normal) (t : H) :
    letI := alg h1
    fixedField H₁ ≃ₐ[fixedField H] fixedField H₁ :=
  letI := alg h1
  { toFun := fun x => ⟨(t : T ≃ₐ[L] T) x, maps h1 hN t x.2⟩
    invFun := fun x => ⟨((t⁻¹ : H) : T ≃ₐ[L] T) x, maps h1 hN t⁻¹ x.2⟩
    left_inv := fun x => Subtype.ext (by
      simp only [Subgroup.coe_inv, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply])
    right_inv := fun x => Subtype.ext (by
      simp only [Subgroup.coe_inv, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply])
    map_mul' := fun x y => Subtype.ext (map_mul (t : T ≃ₐ[L] T) (x : T) y)
    map_add' := fun x y => Subtype.ext (map_add (t : T ≃ₐ[L] T) (x : T) y)
    commutes' := fun c => Subtype.ext ((mem_fixedField_iff _ _).1 c.2 t t.2) }

theorem res_apply {H₁ H : Subgroup (T ≃ₐ[L] T)} (h1 : H₁ ≤ H) (hN : (H₁.subgroupOf H).Normal)
    (t : H) (x : fixedField H₁) :
    ((letI := alg h1; res h1 hN t x : fixedField H₁) : T) = (t : T ≃ₐ[L] T) x := rfl

end GaloisKeyTransferCosetRestriction
end G
end PadicSections

end
