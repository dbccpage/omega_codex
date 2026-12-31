import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.KummerStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerTower.Hilbert90

namespace PadicSections
namespace G

theorem kummerTheoryOrderDividing_holds : KummerTheoryOrderDividing := by
  intro L Ω _ _ _ hA r hr ζ hζ χ ⟨s, hs⟩
  have : Algebra.IsAlgebraic L Ω := hA.isAlgebraic
  set F := IntermediateField.adjoin L (s : Set Ω) with hFd
  have : FiniteDimensional L F := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := L) x).isIntegral)
  have hc : Continuous χ := by
    apply continuous_of_continuousAt_one
    intro U hU
    have h1 : (1 : Multiplicative (ZMod r)) ∈ U := by
      rw [map_one] at hU; exact mem_of_mem_nhds hU
    refine Filter.mem_map.mpr (Filter.mem_of_superset (F.fixingSubgroup_isOpen.mem_nhds F.fixingSubgroup.one_mem) ?_)
    intro σ hσ
    have : χ σ = 1 := hs σ (fun a ha =>
      (IntermediateField.mem_fixingSubgroup_iff F σ).mp hσ a
        (IntermediateField.subset_adjoin L _ (Finset.mem_coe.mpr ha)))
    show χ σ ∈ U
    rw [this]; exact h1
  obtain ⟨y, hy0, ⟨f, hf⟩, hσ⟩ := hilbert90_exists_root_kummerCharacter_eq hA.isAlgClosed hA.isAlgebraic hr hζ χ hc
  exact ⟨y, hy0, ⟨f, hf⟩, hσ⟩

end G
end PadicSections
