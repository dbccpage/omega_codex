import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.IfStatement

noncomputable section

open Pointwise

namespace PadicSections
namespace G

theorem fr0GlueL_holds : Fr0GlueL := by
  intro hE hO hL l n hl hn K _ _ E _ _ _ _ _ _ E' _ _ _ _ _ _ π π' h1 h2 h3 h4 c c' h5 h6 ze hze S hS hI hI' hP
  have hH : GenusZeroNumberField.Hyp l π π' c c' S :=
    hL l n hl hn K E E' π π' h1 h2 h3 h4 c c' h5 h6 ze hze S hS hI hI' hP
  obtain ⟨u, hu1, hu2⟩ := hO K S hS
  obtain ⟨g, be, hg, hm⟩ := hH.2.2.2.2.2.2.2.2 u hu1 hu2
  obtain ⟨Ps, hPs, hbe⟩ := hE l n hl hn K E E' π π' c c' S hH (g, be, GenusZeroNumberField.nrm u)
    ⟨u, hu1, hu2, hg, rfl, hm⟩
  obtain ⟨e, e', -, -, -, hZ, hc⟩ := hm
  refine ⟨Ps, hPs, ?_, ?_⟩
  · obtain ⟨⟨f, hf⟩, -⟩ := hc ⟨0, by omega⟩ rfl
    refine ⟨f, ?_⟩
    have := congrArg (fun y : π'.ker => (y : E')) hf
    rw [hbe, this]
    push_cast
    rfl
  · intro i
    obtain ⟨f, hf⟩ := hZ i
    refine ⟨f, ?_⟩
    have hs := congrArg (fun H : Subgroup π'.ker => (Subtype.val '' (H : Set π'.ker) : Set E')) hf
    simp only [Subgroup.coe_map, Subgroup.coe_pointwise_smul, Set.image_image] at hs
    have hL' : (fun x : π.ker => Ps (x : E)) = (fun x => ((be x : π'.ker) : E')) := by
      funext x; exact hbe x
    rw [hL']
    refine (show (fun x : π.ker => ((be x : π'.ker) : E')) '' _ = _ from hs).trans ?_
    rw [← Set.image_smul, Set.image_image]
    congr 1

end G
end PadicSections
