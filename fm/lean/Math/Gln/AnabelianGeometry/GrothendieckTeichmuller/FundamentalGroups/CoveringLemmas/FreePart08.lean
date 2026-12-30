import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.BraidPart03

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology Set Classical

theorem fibre_free_profinite_of (hFrD : FreenessFact2) (hKerCl : KerCl) (hPiHat : PiHat) (hUBas : UBas) (hREX : P1.RightExactCompletion) (hLEX : P1.CompletionLeftExact) :
    FrP := by
  intro I _ a u v
  obtain ⟨k1, k2⟩ := hKerCl _ _ (fw a) u
  have top : (DiscreteFundamentalGroup u).map (fw a) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨g, hg, e⟩ := (hFrD I a u u).2.2 (mem_univ w)
    exact ⟨g, Subgroup.subset_closure hg, e⟩
  have k3 := k2 (hLEX _ _ _ (Subgroup.subtype_injective _) (Or.inl (by
    rw [Subgroup.range_subtype, top]; infer_instance)))
  refine ⟨mapsTo_univ _ _, fun g hg h hh e => ?_, ?_⟩
  · have m : h⁻¹ * g ∈ {g ∈ P u u | Hat.map (fw a) g = 1} :=
      ⟨P.mul (P.inv hh) hg, by rw [map_mul, map_inv, e, inv_mul_cancel]⟩
    rw [k3] at m
    have : h⁻¹ * g ∈ ({1} : Set _) := closure_minimal (by
      rintro _ ⟨x, ⟨hx, e⟩, rfl⟩
      rw [(hFrD I a u u).2.1 hx ⟨_, discretePathClass_refl u⟩ (e.trans (map_one _).symm), map_one]
      rfl) isClosed_singleton m
    exact (inv_mul_eq_one.1 this).symm
  · unfold SurjOn
    rw [k1 v, (hFrD I a u v).image_eq, image_univ, Hat.dense.closure_range]

end PadicSections.GrothendieckTeichmullerTheory.T
