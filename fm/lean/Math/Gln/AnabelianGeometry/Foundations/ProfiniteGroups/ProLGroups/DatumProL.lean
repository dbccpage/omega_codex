import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Datum

namespace PadicSections
namespace G

theorem cgSdProL_holds {l : ℕ} : QuotientIsProL l := by
  intro D N hN hO
  obtain ⟨a, ha⟩ := D.proL (N.comap (QuotientGroup.mk' (sdJ D)))
    (Subgroup.Normal.comap hN _) (hO.preimage continuous_quot_mk)
  refine ⟨a, ?_⟩
  rw [← ha, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]

end G
end PadicSections
