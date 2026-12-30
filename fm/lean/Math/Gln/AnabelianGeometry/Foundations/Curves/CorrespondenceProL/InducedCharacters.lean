import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.TransferStatements

noncomputable section

namespace PadicSections
namespace G

theorem map_mem_zpowers_iff_of_mulEquiv {G₁ G₂ : Type} [Group G₁] [Group G₂] (φ : G₁ ≃* G₂) (x u : G₁) :
    φ u ∈ Subgroup.zpowers (φ x) ↔ u ∈ Subgroup.zpowers x := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    apply φ.injective
    simpa [map_zpow] using hn
  · rintro ⟨n, rfl⟩
    exact ⟨n, by simp [map_zpow]⟩

theorem inducedCharacterMulEquivInvariant_holds : InducedCharacterMulEquivInvariant := by
  intro G₁ G₂ _ _ φ x ψ
  have hmem : ∀ u : Subgroup.zpowers (φ x), φ.symm (u : G₂) ∈ Subgroup.zpowers x := by
    intro u
    rw [← map_mem_zpowers_iff_of_mulEquiv φ x, MulEquiv.apply_symm_apply]
    exact u.2
  let ψ' : Subgroup.zpowers (φ x) →* ℂˣ :=
    { toFun := fun u => ψ ⟨φ.symm (u : G₂), hmem u⟩
      map_one' := by
        have : (⟨φ.symm ((1 : Subgroup.zpowers (φ x)) : G₂), hmem 1⟩ : Subgroup.zpowers x) = 1 :=
          Subtype.ext (by simp)
        simp only [this, map_one]
      map_mul' := fun u v => by
        have : (⟨φ.symm ((u * v : Subgroup.zpowers (φ x)) : G₂), hmem (u * v)⟩ : Subgroup.zpowers x) =
            ⟨φ.symm (u : G₂), hmem u⟩ * ⟨φ.symm (v : G₂), hmem v⟩ := Subtype.ext (by simp)
        simp only [this, map_mul] }
  refine ⟨ψ', fun n hn u => hn _, fun z => ?_⟩
  unfold inducedCharacterFromCyclic
  rw [← finsum_comp_equiv φ.toEquiv]
  refine finsum_congr fun g => ?_
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv]
  have he : φ g * φ z * (φ g)⁻¹ = φ (g * z * g⁻¹) := by simp [map_mul, map_inv]
  by_cases hm : g * z * g⁻¹ ∈ Subgroup.zpowers x
  · have hm' : φ g * φ z * (φ g)⁻¹ ∈ Subgroup.zpowers (φ x) := by
      rw [he, map_mem_zpowers_iff_of_mulEquiv]; exact hm
    rw [dif_pos hm, dif_pos hm']
    show _ = ((ψ ⟨φ.symm (φ g * φ z * (φ g)⁻¹), hmem ⟨_, hm'⟩⟩ : ℂˣ) : ℂ)
    have e2 : (⟨φ.symm (φ g * φ z * (φ g)⁻¹), hmem ⟨_, hm'⟩⟩ : Subgroup.zpowers x) =
        ⟨g * z * g⁻¹, hm⟩ := Subtype.ext (by show φ.symm _ = _; rw [he, MulEquiv.symm_apply_apply])
    rw [e2]
  · have hm' : φ g * φ z * (φ g)⁻¹ ∉ Subgroup.zpowers (φ x) := by
      rw [he, map_mem_zpowers_iff_of_mulEquiv]; exact hm
    rw [dif_neg hm, dif_neg hm']

end G
end PadicSections

end
