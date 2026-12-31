import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.GroupDatum

noncomputable section

namespace PadicSections
namespace G

variable {l : ℕ}

theorem ptTwSep_mk_closure (D : SdDatum l) (c : D.E) (v : DatumQuotientGroup D) :
    v ∈ (Subgroup.zpowers (QuotientGroup.mk (s := sdJ D) c)).topologicalClosure ↔
      ∃ u ∈ (Subgroup.zpowers c).topologicalClosure, QuotientGroup.mk (s := sdJ D) u = v := by
  have : IsClosed (sdJ D : Set D.E) := Subgroup.isClosed_topologicalClosure _
  have himg : (QuotientGroup.mk (s := sdJ D)) '' ((Subgroup.zpowers c : Subgroup D.E) : Set D.E) =
      ((Subgroup.zpowers (QuotientGroup.mk (s := sdJ D) c) : Subgroup (DatumQuotientGroup D)) : Set (DatumQuotientGroup D)) := by
    ext w
    simp only [Set.mem_image, SetLike.mem_coe, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨u, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (QuotientGroup.mk_zpow _ _ n).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨c ^ n, ⟨n, rfl⟩, QuotientGroup.mk_zpow _ _ n⟩
  have key := image_closure_of_isCompact (isClosed_closure.isCompact)
    (f := QuotientGroup.mk (s := sdJ D))
    (s := ((Subgroup.zpowers c : Subgroup D.E) : Set D.E)) continuous_quot_mk.continuousOn
  rw [himg] at key
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, ← key]
  simp only [Set.mem_image]
  rfl

end G
end PadicSections

end
