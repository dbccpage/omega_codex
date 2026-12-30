import Gln.AnabelianGeometry.GrothendieckTeichmuller.GroupTheory.BraidHomomorphisms.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.GroupTheory.BraidHomomorphisms.Part04

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

theorem rhoM_holds : RhoM := by
  intro hk hr ⟨br, ha⟩
  obtain ⟨ρ, hb, hc⟩ := hr br ha
  obtain ⟨h1, h2⟩ := braidRep_permutation_conj br ρ hk ha hb hc
  obtain ⟨h3, h4, h5⟩ := braidRep_three_points_conj br ρ hk ha hb hc
  exact ⟨ρ, ⟨hb, h1, h2, h3, h4, h5⟩⟩

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
