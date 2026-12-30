import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CycleJets

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IffZ (J : ActionCondition₂ p) : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x → GaloisEigenclassElements p ρ ⊆ Cusp x →
    ∀ c : Fin n, MagnusFoxCusps.AtCusp p ρ (x c) → (J H0 F ρ ↔ OnlyWeightsZeroOne p ρ)
def LocalTheoremEquivalenceWithCusps (J : ActionCondition₂ p) : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (c0 : Fin n),
    ProP p F → MarkSys p α β x → L0.Ext p ρ1 ρ x → MagnusFoxCusps.AtCusp p ρ (x c0) → L0.NoStableNoncuspidalProcyclic p ρ1 x →
    ((openSubgroupHomologyHodgeTate p H0 F ρ ∧ J H0 F ρ) ↔ L1.IsCurve1 p ρ1 x g)
def ExistsInstanceWithCusps (J : ActionCondition₂ p) : Prop := p ≠ 2 → ∀ (g n : ℕ), 1 ≤ n → 3 ≤ 2 * g + n →
    ∃ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F)
      (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (ρ : H0 →* MulAut F)
      (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x ∧ J H0 F ρ

end
end AbsoluteGrothendieck.UniformWeights
