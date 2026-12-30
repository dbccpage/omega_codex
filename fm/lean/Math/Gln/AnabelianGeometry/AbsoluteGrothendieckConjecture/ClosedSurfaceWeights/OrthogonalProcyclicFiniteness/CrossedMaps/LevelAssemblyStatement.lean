import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CrossedMaps.MeasureLevels

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def compatibleLevelsAssemble : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (C U0 : Subgroup F), IsOpen (U0 : Set F) → C ≤ U0 →
    ∀ w : ∀ U : Subgroup F, F → F ⧸ U → ZMod p,
    (∀ U : Subgroup F, IsOpen (U : Set F) → C ≤ U → U ≤ U0 → isCosetCrossedMap p U (w U)) →
    (∀ (U V : Subgroup F) (hVU : V ≤ U), IsOpen (V : Set F) → C ≤ V → U ≤ U0 →
      cosetPushforward p hVU (w V) = w U) →
    ∃ d : F → measureModP p (F ⧸ C), isCrossedMeasureMap p d ∧
      ∀ (U : Subgroup F) (hU : IsOpen (U : Set F)) (hCU : C ≤ U), U ≤ U0 →
        ∀ (g : F) (φ : F ⧸ U → ZMod p), d g (cosetFunctionPullback p hU hCU φ) = ∑ᶠ q, φ q * w U g q

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
