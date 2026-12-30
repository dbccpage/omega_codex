import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FiniteOfFinitelyGenerated

theorem fin_of_fg {K F M : Type} [Field K] [Field F] [Field M] [Algebra K F] [Algebra F M]
    [Algebra K M] [IsScalarTower K F M] (hfg : (⊤ : IntermediateField K M).FG)
    (halg : Algebra.IsAlgebraic F M) : FiniteDimensional F M := by
  obtain ⟨s, hs⟩ := hfg
  have htop : IntermediateField.adjoin F (s : Set M) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin K (s : Set M) := by rw [hs]; trivial
    have hle : IntermediateField.adjoin K (s : Set M) ≤
        (IntermediateField.adjoin F (s : Set M)).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      exact IntermediateField.subset_adjoin F _ hy
    exact hle hx
  have hfd : FiniteDimensional F (IntermediateField.adjoin F (s : Set M)) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (halg.isAlgebraic x).isIntegral)
  rw [htop] at hfd
  exact (IntermediateField.topEquiv (F := F) (E := M)).toLinearEquiv.finiteDimensional

end FiniteOfFinitelyGenerated
end G
end PadicSections
