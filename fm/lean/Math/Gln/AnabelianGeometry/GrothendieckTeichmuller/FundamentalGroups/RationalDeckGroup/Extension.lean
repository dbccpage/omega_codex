import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.R
open PadicSections.GrothendieckTeichmullerTheory

theorem eq_on_profiniteFundamentalGroup_of_loops {Y H : Type} [TopologicalSpace Y] [TopologicalSpace H] [T2Space H] {x : Y} {f g : G Y → H}
    (hf : ContinuousOn f (ProfiniteFundamentalGroup x : Set (G Y))) (hg : ContinuousOn g (ProfiniteFundamentalGroup x : Set (G Y)))
    (h : ∀ p : Path x x, f (cls p) = g (cls p)) : ∀ y ∈ ProfiniteFundamentalGroup x, f y = g y := by
  have hs : (ProfiniteFundamentalGroup x : Set (G Y)) = P x x := Set.ext fun _ => mem_Pi
  rw [hs] at hf hg
  have hE : Set.EqOn f g (P x x) := by
    refine Set.EqOn.of_subset_closure (s := PathClassesBetween x x) ?_ hf hg subset_closure subset_rfl
    rintro _ ⟨p, rfl⟩
    exact h p
  intro y hy
  exact hE (mem_Pi.mp hy)

end PadicSections.GrothendieckTeichmullerTheory.R
