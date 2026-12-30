import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Datum

namespace PadicSections
namespace G

theorem quotientTotallyDisconnected_holds (l : ℕ) : QuotientTotallyDisconnected l := by
  intro D
  rw [totallyDisconnectedSpace_iff_connectedComponent_one]
  refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponent, ?_⟩
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H g =>
    by_contra hne
    have hg : g ∉ sdJ D := fun h => hne ((QuotientGroup.eq_one_iff g).2 h)
    have hJ := ProfiniteGrp.closedSubgroup_eq_sInf_open (G := D.E)
      ⟨sdJ D, Subgroup.isClosed_topologicalClosure _⟩
    have hg' : g ∉ sInf {N : Subgroup D.E | IsOpen (N : Set D.E) ∧ sdJ D ≤ N} := by
      intro h; apply hg
      have hJ' : sdJ D = sInf {N : Subgroup D.E | IsOpen (N : Set D.E) ∧ sdJ D ≤ N} := hJ
      rw [hJ']; exact h
    rw [Subgroup.mem_sInf] at hg'
    simp only [not_forall] at hg'
    obtain ⟨N, ⟨hNo, hJN⟩, hgN⟩ := hg'
    let N' : Subgroup (DatumQuotientGroup D) := N.map (QuotientGroup.mk' (sdJ D))
    have hN'o : IsOpen (N' : Set (DatumQuotientGroup D)) := by
      simp only [N', Subgroup.coe_map, QuotientGroup.coe_mk']
      exact QuotientGroup.isOpenMap_coe _ hNo
    have hcl : IsClopen (N' : Set (DatumQuotientGroup D)) := ⟨Subgroup.isClosed_of_isOpen _ hN'o, hN'o⟩
    have hsub := hcl.connectedComponent_subset (x := (1 : DatumQuotientGroup D)) N'.one_mem
    obtain ⟨n, hn, hne'⟩ := Subgroup.mem_map.1 (hsub hq)
    apply hgN
    have h2 : n⁻¹ * g ∈ sdJ D := (QuotientGroup.eq).1 hne'
    have h3 : n⁻¹ * g ∈ N := hJN h2
    simpa using N.mul_mem hn h3

end G
end PadicSections
