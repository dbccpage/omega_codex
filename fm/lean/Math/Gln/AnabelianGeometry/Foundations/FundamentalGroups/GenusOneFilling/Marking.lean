import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.Substatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Stabilisers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.ProcyclicImage

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace MarkingDescentQuotient

open B HR FrattiniFrame TowerRestriction PlacesAboveRestriction

theorem markingDescendsToQuotient_holds : PadicSections.G.GenusOneFreeBasis.MarkingDescendsToQuotient := by
  unfold PadicSections.G.GenusOneFreeBasis.MarkingDescendsToQuotient
  intro k L A _ _ _ _ _ l _ E E' _ _ _ _ _ _ _ _ F F' q hq hF hFF n m c c' S σ hS hσ hc al al' res
    hres hal hM i
  have hsub : Set.range (S ∘ σ) ⊆ Set.range S := by
    rintro _ ⟨j, rfl⟩
    exact ⟨σ j, rfl⟩
  obtain ⟨W, ⟨V, hV, hWV⟩, f, hf⟩ := hM (σ i)
  obtain ⟨-, h2, h3⟩ := RestrictionStabilizerProof.stab l _ _ hsub res hres
  obtain ⟨W₀, hA⟩ := h2 W
  have hmem : ∀ x : F, q x ∈ F' := fun x => by
    rw [← hFF]
    exact Subgroup.mem_map_of_mem q x.2
  let qF : F →* F' :=
    { toFun := fun x => ⟨q x, hmem x⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  have hqc : Continuous qF := continuous_induced_rng.2 (hq.comp continuous_subtype_val)
  have hcomp : al'.toMulEquiv.toMonoidHom.comp res = qF.comp al.toMulEquiv.toMonoidHom :=
    MonoidHom.ext fun s => Subtype.ext (hal s)
  have hci : c' i = qF (c (σ i)) := Subtype.ext (hc i)
  refine ⟨W₀, ⟨V, hV, ?_⟩, qF f, ?_⟩
  · rw [← hWV]
    ext x
    have hx := (above_iff l hsub W W₀).1 hA (algebraMap L _ x)
    rw [AlgHom.commutes] at hx
    exact hx.symm
  · rw [← h3 W W₀ hA, Subgroup.map_map, hcomp, ← Subgroup.map_map, hf, hci]
    exact MarkingDescentImage.img F F' hF qF hqc f (c (σ i))

end MarkingDescentQuotient
end G
end PadicSections
