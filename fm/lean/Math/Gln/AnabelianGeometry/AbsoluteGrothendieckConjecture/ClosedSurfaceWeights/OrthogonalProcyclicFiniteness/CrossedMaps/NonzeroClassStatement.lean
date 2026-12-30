import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CrossedMaps.MeasureLevels

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def compatibleLevelsNonzeroClass : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → Surf p (⊤ : Subgroup F) →
    ∀ (c : F) (U0 : Subgroup F), IsOpen (U0 : Set F) → Cyc c ≤ U0 →
    (∃ χ : F → ZMod p, isLocallyConstantHomOn p U0 χ ∧ χ c ≠ 0) →
    ∃ w : ∀ U : Subgroup F, F → F ⧸ U → ZMod p,
      (∀ U : Subgroup F, IsOpen (U : Set F) → Cyc c ≤ U → U ≤ U0 → isCosetCrossedMap p U (w U)) ∧
      (∀ (U V : Subgroup F) (hVU : V ≤ U), IsOpen (V : Set F) → Cyc c ≤ V → U ≤ U0 →
        cosetPushforward p hVU (w V) = w U) ∧
      ∃ h ∈ U0, w U0 h ((1 : F) : F ⧸ U0) ≠ 0

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
