import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSeparation.PlacesUnder
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSeparation.ClosureImage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.StabilizerSurjective

noncomputable section

namespace PadicSections
namespace G

open B

theorem ptTwSep_map_closure {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (f : G →* H) (hf : Continuous f)
    {c u : G} (hu : u ∈ (Subgroup.zpowers c).topologicalClosure) :
    f u ∈ (Subgroup.zpowers (f c)).topologicalClosure := by
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe] at hu ⊢
  have h1 := image_closure_subset_closure_image hf ⟨u, hu, rfl⟩
  refine closure_mono ?_ h1
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_zpowers_iff] at hx ⊢
  obtain ⟨n, rfl⟩ := hx
  exact ⟨n, (map_zpow f c n).symm⟩

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S S' : Set (HPlace k L)}
  (D : SdDatum l) (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l S') (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l S)

theorem ptTwSep_stab_ge (hle : twT k L A l S ≤ twT k L A l S')
    (hrest : ∀ (g : D.E) (y : twT k L A l S) (y' : twT k L A l S'), (y' : A) = (y : A) →
      ((eb (g : DatumQuotientGroup D) y : twT k L A l S) : A) = ((e g y' : twT k L A l S') : A))
    {c : D.E} {Wc : towerPlace k L A l S'}
    (hst : twStab Wc = (Subgroup.zpowers (e c)).topologicalClosure) {X : towerPlace k L A l S}
    (hU : ptTwSepUnder X Wc) {v : DatumQuotientGroup D}
    (hv : v ∈ (Subgroup.zpowers (QuotientGroup.mk (s := sdJ D) c)).topologicalClosure) :
    eb v ∈ twStab X := by
  obtain ⟨u, hu, rfl⟩ := (ptTwSep_mk_closure D c v).1 hv
  refine ptTwSep_stab_of_res hle hU (g' := e u) ?_ (fun y y' hy => (hrest u y y' hy).symm)
  rw [hst]
  exact ptTwSep_map_closure e.toMulEquiv.toMonoidHom e.continuous hu

theorem ptTwSep_stab_le (hb : twBase k L A l) (hSS : S ⊆ S')
    (hle : twT k L A l S ≤ twT k L A l S')
    (hrest : ∀ (g : D.E) (y : twT k L A l S) (y' : twT k L A l S'), (y' : A) = (y : A) →
      ((eb (g : DatumQuotientGroup D) y : twT k L A l S) : A) = ((e g y' : twT k L A l S') : A))
    {c : D.E} {Wc : towerPlace k L A l S'}
    (hst : twStab Wc = (Subgroup.zpowers (e c)).topologicalClosure) {X : towerPlace k L A l S}
    (hU : ptTwSepUnder X Wc) {g : towerGaloisGroup₂ k L A l S} (hg : g ∈ twStab X) :
    ∃ v ∈ (Subgroup.zpowers (QuotientGroup.mk (s := sdJ D) c)).topologicalClosure, eb v = g := by
  obtain ⟨g', hg', hr⟩ := inertiaRestrictionSurjective_holds k L A l S S' hb hSS X Wc hU g hg
  rw [hst] at hg'
  have hu : e.symm g' ∈ (Subgroup.zpowers c).topologicalClosure := by
    have := ptTwSep_map_closure e.symm.toMulEquiv.toMonoidHom e.symm.continuous hg'
    change e.symm g' ∈ (Subgroup.zpowers (e.symm (e c))).topologicalClosure at this
    rwa [ContinuousMulEquiv.symm_apply_apply] at this
  refine ⟨_, (ptTwSep_mk_closure D c _).2 ⟨e.symm g', hu, rfl⟩, ?_⟩
  ext y
  have h1 := hrest (e.symm g') y ⟨(y : A), hle y.2⟩ rfl
  rw [ContinuousMulEquiv.apply_symm_apply] at h1
  rw [h1]
  exact hr y _ rfl

end G
end PadicSections

end
