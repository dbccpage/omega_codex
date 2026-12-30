import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.DensityOnePoint.ImmediateCompletion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.DensityOnePoint.TwoLevels
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.DensityOnePoint.UnitTripleSum

namespace AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
open NumberField IsDedekindDomain AbsoluteGrothendieck.DegreeOnePrimeRigidity
noncomputable section

theorem completionIsImmediate_holds : CompletionIsImmediate := im_main

theorem linesAtDensityOne_of_eigenbasisWeightCount : MarkedClassesExistUnique → EigenbasisWeightCount → LinesAtDensityOne := d1_main

theorem densityOneLinesFirstHalf_of_linesAtDensityOne : MarkedExtensionProperties → MarkedClassesExistUnique → LevelStatement → LinesAtDensityOne → DensityOneLinesFirstHalf := by
  intro hTy hEx hLev hD1 k _ _ E _ _ _ _ _ _ pr ε m x e P hE hBig hε hc hs hPre hMk
  have hCuspClassesInvariant : Mark pr x := hTy k E pr (m + 3) x (by omega) hc hs hPre hMk
  refine ⟨(hEx k E pr ε m x hε hCuspClassesInvariant).1, fun d hd hVal hP hF => ?_⟩
  have hgood : ∀ v ∈ P, ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
      (w : Valuation K (WithZero (Multiplicative ℤ))) (y : Fin (m + 2) → K), Good pr ε x v K w y := by
    intro v hv
    obtain ⟨y, hy, hf⟩ := hF v hv
    have hl := hLev k E pr ε m x (v.adicCompletion k) y hε hCuspClassesInvariant hf
    exact ⟨v.adicCompletion k, inferInstance, inferInstance, Valued.v, y, completionIsImmediate_holds k v, hy, fun M _ => hl M,
      fun B => ⟨⟨B + 1, B.succ_pos⟩, 1, Nat.lt_succ_self B, isUnit_one, hl _⟩⟩
  obtain ⟨p, hp0, hp1, hpi, hpe, -, h3⟩ := hD1 k E pr ε m x e d P hE hBig hε hCuspClassesInvariant hd hVal hP hgood
  exact ⟨p, hp0, hp1, hpi, hpe, fun v y hy hf => h3 v (v.adicCompletion k) Valued.v y (completionIsImmediate_holds k v) hy
    (hLev k E pr ε m x (v.adicCompletion k) y hε hCuspClassesInvariant hf)⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
