import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Statement

namespace PadicSections
namespace G

theorem cgOrb_holds : FiniteOrbitOpenCentralizer := by
  intro G _ _ _ _ _ g U hU hfin
  refine ⟨U ⊓ Subgroup.centralizer {g}, ?_, inf_le_left, ?_⟩
  · set S := {h : G | ∃ u ∈ U, h = u * g * u⁻¹} with hS
    have hT : IsClosed (S \ {g}) := (hfin.sdiff).isClosed
    have hf : Continuous fun u : G => u * g * u⁻¹ := by fun_prop
    have hO : IsOpen ((fun u : G => u * g * u⁻¹) ⁻¹' (S \ {g})ᶜ ∩ (U : Set G)) :=
      (hT.isOpen_compl.preimage hf).inter hU
    have h1 : (1 : G) ∈ (fun u : G => u * g * u⁻¹) ⁻¹' (S \ {g})ᶜ ∩ (U : Set G) := by
      refine ⟨?_, U.one_mem⟩
      simp
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    refine Filter.mem_of_superset (hO.mem_nhds h1) ?_
    rintro u ⟨hu1, hu2⟩
    have hmem : u * g * u⁻¹ ∈ S := ⟨u, hu2, rfl⟩
    have heq : u * g * u⁻¹ = g := by
      by_contra hne
      exact hu1 ⟨hmem, hne⟩
    refine Subgroup.mem_inf.mpr ⟨hu2, ?_⟩
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    calc h * u = u * h * u⁻¹ * u := by rw [heq]
      _ = u * h := by group
  · intro c hc
    have := (Subgroup.mem_inf.mp hc).2
    rw [Subgroup.mem_centralizer_iff] at this
    exact (this g rfl).symm

end G
end PadicSections
