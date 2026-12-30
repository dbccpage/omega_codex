import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Pushforward

noncomputable section

namespace PadicSections
namespace G

section
variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']

def symmRestrictMapSubgroup (f : G ≃ₜ* G') (H : Subgroup G) : H.map f.toMulEquiv.toMonoidHom →* H where
  toFun y := ⟨f.symm y.1, by
    obtain ⟨h, hh, e⟩ := Subgroup.mem_map.1 y.2
    have : f.symm y.1 = h := by rw [← e]; exact f.symm_apply_apply h
    rw [this]; exact hh⟩
  map_one' := Subtype.ext (map_one f.symm)
  map_mul' a b := Subtype.ext (map_mul f.symm a.1 b.1)

theorem symmRestrictMapSubgroup_cont (f : G ≃ₜ* G') (H : Subgroup G) : Continuous (symmRestrictMapSubgroup f H) :=
  continuous_induced_rng.2 (f.symm.continuous.comp continuous_subtype_val)

theorem eigF_transport {l : ℕ} (f : G ≃ₜ* G') (σ : G ≃* G)
    (h : CgEigF l ((f.symm.toMulEquiv.trans σ).trans f.toMulEquiv)) : CgEigF l σ := by
  intro H hH hs hs' u hu χ
  set H' : Subgroup G' := H.map f.toMulEquiv.toMonoidHom with hH'def
  have hH' : IsOpen (H' : Set G') := by
    have : (H' : Set G') = f '' H := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    rw [this]; exact f.toHomeomorph.isOpenMap _ hH
  have hs1 : H' ≤ H'.comap ((f.symm.toMulEquiv.trans σ).trans f.toMulEquiv).toMonoidHom := by
    intro y hy
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hy
    refine Subgroup.mem_map.2 ⟨σ g, hs hg, ?_⟩
    show f (σ g) = f (σ (f.symm (f g)))
    rw [f.symm_apply_apply]
  have hs2 : H' ≤ H'.comap ((f.symm.toMulEquiv.trans σ).trans f.toMulEquiv).symm.toMonoidHom := by
    intro y hy
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hy
    refine Subgroup.mem_map.2 ⟨σ.symm g, hs' hg, ?_⟩
    show f (σ.symm g) = (f.symm.toMulEquiv).symm (σ.symm (f.symm (f g)))
    rw [f.symm_apply_apply]; rfl
  let u' : H' := ⟨f u.1, Subgroup.mem_map.2 ⟨u.1, u.2, rfl⟩⟩
  have hu' : ((f.symm.toMulEquiv.trans σ).trans f.toMulEquiv) u'.1 = u'.1 := by
    show f (σ (f.symm (f u.1))) = f u.1
    rw [f.symm_apply_apply, hu]
  let χ' : CgChar l H' := ⟨χ.1.comp (symmRestrictMapSubgroup f H), by
    rw [← MonoidHom.comap_ker]
    exact χ.2.preimage (symmRestrictMapSubgroup_cont f H)⟩
  have h1 : χ.1 (symmRestrictMapSubgroup f H u') = 1 := h H' hH' hs1 hs2 u' hu' χ'
  have e : symmRestrictMapSubgroup f H u' = u := Subtype.ext (f.symm_apply_apply u.1)
  rwa [e] at h1

end

end G
end PadicSections

end
