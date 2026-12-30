import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FilledCusps.NormaliserSurjective
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FilledCusps.NormaliserClosed

noncomputable section
open Pointwise

namespace PadicSections.G.Kal

theorem exists_continuous_section_of_cuspGroupNormalizer {G E E' : Type} [Group G] [TopologicalSpace G] [T2Space G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] {n : ℕ}
    (π : E →* G) (hπc : Continuous π) (hπs : Function.Surjective π) (c : Fin n → π.ker) (i : Fin n)
    (hK : GenusZeroNumberField.Keeps π c) (hin : ∀ f : π.ker, (f : E) ∈ cuspGroupNormalizer π c i → f ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i)
    (q : E →* E') (hqc : Continuous q) (hqZ : ∀ z ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i, q (z : E) = 1)
    (π' : E' →* G) (hπ'c : Continuous π') (hπq : ∀ x, π' (q x) = π x) :
    ∃ s : G →* E', Continuous s ∧ (∀ g, π' (s g) = g) ∧ ∀ e ∈ cuspGroupNormalizer π c i, s (π e) = q e := by
  set N := cuspGroupNormalizer π c i with hN
  let M : Subgroup E' := N.map q
  have hbij : Function.Bijective (π'.comp M.subtype) := by
    constructor
    · rintro ⟨_, e₁, he₁, rfl⟩ ⟨_, e₂, he₂, rfl⟩ h
      simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply, hπq] at h
      have hk : e₁⁻¹ * e₂ ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
      have hz := hin ⟨e₁⁻¹ * e₂, hk⟩ (N.mul_mem (N.inv_mem he₁) he₂)
      have h1 := hqZ _ hz
      simp only [map_mul, map_inv] at h1
      apply Subtype.ext
      show q e₁ = q e₂
      exact (inv_mul_eq_one.1 h1)
    · intro g
      obtain ⟨e, rfl⟩ := hπs g
      obtain ⟨f, hf⟩ := exists_inv_mul_mem_cuspGroupNormalizer π c i hK e
      refine ⟨⟨q ((f : E)⁻¹ * e), _, hf, rfl⟩, ?_⟩
      simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply, hπq, map_mul, map_inv]
      rw [show π (f : E) = 1 from f.2, inv_one, one_mul]
  let φ := MulEquiv.ofBijective _ hbij
  have hMc : CompactSpace M := by
    apply isCompact_iff_compactSpace.1
    rw [Subgroup.coe_map]
    exact ((isClosed_cuspGroupNormalizer π hπc c i).isCompact).image hqc
  have hφc : Continuous (π'.comp M.subtype) := hπ'c.comp continuous_subtype_val
  let h : M ≃ₜ G := Continuous.homeoOfEquivCompactToT2 (f := φ.toEquiv) hφc
  refine ⟨M.subtype.comp φ.symm.toMonoidHom, ?_, ?_, ?_⟩
  · exact continuous_subtype_val.comp h.symm.continuous
  · intro g
    exact φ.apply_symm_apply g
  · intro e he
    have : φ.symm (π e) = ⟨q e, e, he, rfl⟩ := by
      rw [MulEquiv.symm_apply_eq]
      apply Eq.symm
      show π' (q e) = π e
      exact hπq e
    simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [this]

end PadicSections.G.Kal
