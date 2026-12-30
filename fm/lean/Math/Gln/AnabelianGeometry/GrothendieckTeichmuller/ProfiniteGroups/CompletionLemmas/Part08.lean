import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Basic

namespace PadicSections.GrothendieckTeichmullerTheory
namespace FreeProfiniteGroupLemmas

private theorem inv_app {a : RatFuncAbsoluteGaloisGroup} {σ : Qb ≃ₐ[ℚ] Qb} (ha : ∀ c : Qb, a c = σ c) (c : Qb) :
    a⁻¹ (c : RatFuncClosure₂) = (σ.symm c : Qb) := by
  have h := ha (σ.symm c)
  rw [AlgEquiv.apply_symm_apply] at h
  exact (AlgEquiv.symm_apply_eq a).2 h.symm

private theorem mix_mem {a a' : RatFuncAbsoluteGaloisGroup} {σ : Qb ≃ₐ[ℚ] Qb} (ha : ∀ c : Qb, a c = σ c)
    (ha' : ∀ c : Qb, a' c = σ c) {g : RatFuncAbsoluteGaloisGroup} (hg : g ∈ GeometricGaloisGroup₂) : a' * g * a⁻¹ ∈ GeometricGaloisGroup₂ := by
  intro c
  have hg' : ∀ c : Qb, g c = c := hg
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, inv_app ha, hg', ha', AlgEquiv.apply_symm_apply]

theorem outerClassStatement_holds : OuterClassStatement := by
  intro h0 j π σ m f m' f' hm hg hg' ⟨a, ha, hb⟩ ⟨a', ha', hb'⟩
  refine (h0 m f hg).2 m' f' (π ⟨a' * 1 * a⁻¹, mix_mem ha ha' GeometricGaloisGroup₂.one_mem⟩) hg' fun w => ?_
  obtain ⟨g, rfl⟩ := hm.onto w
  rw [← hb g ⟨_, mix_mem ha ha g.2⟩ rfl, ← hb' g ⟨_, mix_mem ha' ha' g.2⟩ rfl,
    ← map_inv π, ← map_mul π, ← map_mul π]
  congr 1
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  group

end FreeProfiniteGroupLemmas
end PadicSections.GrothendieckTeichmullerTheory
