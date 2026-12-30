import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part04

namespace PadicSections
namespace G

variable {l : ℕ} {ka₁ ka₂ K₁ K₂ : Type} [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
  [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]

omit [Field ka₁] [Field ka₂] [Algebra ka₁ K₁] [Algebra ka₂ K₂] in
theorem partner_subgroup_mono (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) {G H : Subgroup (Gal ka₂ K₂ l)}
    (h : G ≤ H) : partner al G ≤ partner al H := Subgroup.map_mono h

omit [Field ka₁] [Field ka₂] [Algebra ka₁ K₁] [Algebra ka₂ K₂] in
theorem isOpenSub_partner (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) {H : Subgroup (Gal ka₂ K₂ l)}
    (hH : IsOpenSub H) : IsOpenSub (partner al H) := by
  unfold IsOpenSub partner at *
  rw [Subgroup.coe_map]
  exact al.toHomeomorph.isOpenMap _ hH

theorem map_mem_partner_inf_delta (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (hS : ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al)
    (H : Subgroup (Gal ka₂ K₂ l)) {g : Gal ka₂ K₂ l} (hg : g ∈ H ⊓ Delta ka₂ K₂ l) :
    al g ∈ partner al H ⊓ Delta ka₁ K₁ l := by
  refine ⟨⟨g, hg.1, rfl⟩, ?_⟩
  have h0 : ActsAs ka₂ K₂ l g 0 := by
    intro x hx
    simpa using hg.2 x hx
  have h1 := (hS.2.2.2.2.2.2 g 0 (Nat.zero_le _)).1 h0
  intro x hx
  simpa using h1 x hx

end G
end PadicSections
