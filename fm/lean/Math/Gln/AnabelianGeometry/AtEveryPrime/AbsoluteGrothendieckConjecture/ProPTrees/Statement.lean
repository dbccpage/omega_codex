import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement


namespace AbsoluteGrothendieck.ProPTreeDecomposition
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def GraphOfGroupsVertexTheoremAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∃ (k r : ℕ) (z : Fin k → F) (D : Fin r → Subgroup F) (o t : Fin k → Fin r) (a a' : Fin k → F)
      (gv nv : Fin r → ℕ) (α' β' : ∀ v, Fin (gv v) → D v) (y : ∀ v, Fin (nv v) → D v),
      GraphOf p x z D o t a a' gv nv α' β' y ∧ GaloisEigenclassElements p ρ ⊆ Cusp z ∧ (∀ s, MaxCyc (z s) ∧ WtC p ρ (z s) 1) ∧
      ∀ v, ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F) (ρ1 : H1 →* MulAut (D v)),
        TwistOn p ρ (D v) H1 h f ρ1 ∧ MarkedGaloisHypothesesAtEveryPrime p H1 (D v) ρ1 (α' v) (β' v) (y v) ∧
        GaloisEigenclassElements p ρ1 ⊆ Cusp (y v) ∧ (OnlyWeightsZeroOne p ρ → OnlyWeightsZeroOne p ρ1)

end

end AbsoluteGrothendieck.ProPTreeDecomposition
