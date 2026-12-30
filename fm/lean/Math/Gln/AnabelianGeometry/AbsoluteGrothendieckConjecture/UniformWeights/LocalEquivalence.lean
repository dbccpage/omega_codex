import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CuspEquivalences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Statement

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ConditionsIffGroupOfCurve (J : ActionCondition₂ p) : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (c0 : Fin n),
    ProP p F → MarkSys p α β x → L0.Ext p ρ1 ρ x → MagnusFoxCusps.AtCusp p ρ (x c0) →
    ((openSubgroupHomologyHodgeTate p H0 F ρ ∧ J H0 F ρ ∧ L0.NoStableNoncuspidalProcyclic p ρ1 x) ↔ L1.IsCurve1 p ρ1 x g)
def ExistsInstanceOfLocalHypotheses (J : ActionCondition₂ p) : Prop := p ≠ 2 → ∀ (g n : ℕ) (c0 : Fin n), 3 ≤ 2 * g + n →
    ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) (_ : Group F) (_ : TopologicalSpace F)
      (_ : IsTopologicalGroup F) (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F)
      (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x ∧
      J H0 F ρ ∧ L0.Ext p ρ1 ρ x ∧ MagnusFoxCusps.AtCusp p ρ (x c0) ∧ L0.NoStableNoncuspidalProcyclic p ρ1 x ∧ GaloisEigenclassElements p ρ ⊆ Cusp x ∧ L1.IsCurve1 p ρ1 x g

end
end AbsoluteGrothendieck.UniformWeights
