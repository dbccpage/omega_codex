import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem exists_continuousMulEquiv_of_ker_eq₂ {G₁ T₁ T₂ : Type*} [Group G₁] [Group T₁] [Group T₂] [TopologicalSpace G₁]
    [TopologicalSpace T₁] [TopologicalSpace T₂] [CompactSpace G₁] [T2Space T₁] [T2Space T₂]
    (r : G₁ →* T₁) (F : G₁ →* T₂) (hrc : Continuous r) (hFc : Continuous F)
    (hr : Function.Surjective r) (hF : Function.Surjective F) (hk : ∀ g, r g = 1 ↔ F g = 1) :
    ∃ e : T₁ ≃ₜ* T₂, ∀ g, e (r g) = F g := by
  have hker : r.ker = F.ker := by
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    exact hk g
  let E1 := (QuotientGroup.quotientKerEquivOfSurjective r hr).symm
  let E2 := QuotientGroup.quotientMulEquivOfEq hker
  let E3 := QuotientGroup.quotientKerEquivOfSurjective F hF
  let e0 : T₁ ≃* T₂ := E1.trans (E2.trans E3)
  have he0 : ∀ g, e0 (r g) = F g := by
    intro g
    have h1 : E1 (r g) = (g : G₁ ⧸ r.ker) := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    show E3 (E2 (E1 (r g))) = F g
    rw [h1]
    rfl
  have he0s : ∀ g, e0.symm (F g) = r g := by
    intro g
    rw [MulEquiv.symm_apply_eq, he0]
  have c1 : Continuous e0 := by
    rw [continuous_iff_isClosed]
    intro C hC
    have : (e0 ⁻¹' C) = r '' (F ⁻¹' C) := by
      ext x
      constructor
      · intro hx
        obtain ⟨g, rfl⟩ := hr x
        exact ⟨g, by simpa [Set.mem_preimage, he0] using hx, rfl⟩
      · rintro ⟨g, hg, rfl⟩
        simpa [Set.mem_preimage, he0] using hg
    rw [this]
    exact ((hC.preimage hFc).isCompact.image hrc).isClosed
  have c2 : Continuous e0.symm := by
    rw [continuous_iff_isClosed]
    intro C hC
    have : (e0.symm ⁻¹' C) = F '' (r ⁻¹' C) := by
      ext x
      constructor
      · intro hx
        obtain ⟨g, rfl⟩ := hF x
        exact ⟨g, by simpa [Set.mem_preimage, he0s] using hx, rfl⟩
      · rintro ⟨g, hg, rfl⟩
        simpa [Set.mem_preimage, he0s] using hg
    rw [this]
    exact ((hC.preimage hrc).isCompact.image hFc).isClosed
  exact ⟨{ e0 with continuous_toFun := c1, continuous_invFun := c2 }, he0⟩

end G
end PadicSections

end
