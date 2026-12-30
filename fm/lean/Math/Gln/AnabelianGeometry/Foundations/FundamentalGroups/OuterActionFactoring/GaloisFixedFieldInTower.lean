import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FixedFieldUnramified
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FinitelyGenerated

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem towerGaloisProperty_main : TowerGaloisProperty := by
  intro k L A _ _ _ _ _ _ _ _ _ hA hLA l hl _ S _ N hNn hNo hpow hstab si hsi
  have := hA
  have : Algebra.IsAlgebraic L A := hLA
  apply mem_of_fixes_separableFixedField N hNo si
  intro x hx
  haveI := finiteDimensional_separableFixedField N hNo
  have hM : separableFixedField N ≤ twT k L A l S := by
    unfold twT
    exact le_iSup (f := fun E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E} => E.1)
      ⟨separableFixedField N, finiteDimensional_separableFixedField N hNo, isGalois_separableFixedField N hNn,
        finrank_separableFixedField_eq_pow l hl N hNo hNn hpow,
        unramifiedOff_of_fixed_by_stabilizers S N hstab _ (fun u hu y hy => (mem_sepFix.1 hy).1 u hu)⟩
  exact hsi ⟨x, hM hx⟩

theorem proLFinitelyGenerated_and_towerGaloisProperty (hIo : TowerEmbeddingExists) (hLim : TowerReductionExists) (hK : ConstantReductionRankOne)
    (hFg : TowerGroupTopologicallyFG) : GaloisGroupProLFinitelyGenerated ∧ TowerGaloisProperty :=
  ⟨extendedTower_proL_finitelyGenerated hIo hLim hK hFg, towerGaloisProperty_main⟩

end G
end PadicSections
