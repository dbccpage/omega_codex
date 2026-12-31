import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CurveTower.GroupConditionEquivalence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CurveTowerFromActions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SmoothCurveNoNode.ProcyclicGroupTheory
open AbsoluteGrothendieck.L0 (NoStableNoncuspidalProcyclic)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem smoothCurveGroupNoNode_of_points_atEveryPrime (hC : N.CompleteCurveGivesTowerAtEveryPrime p) (hT : N.TowerPropertyAtEveryPrime p) (hN : N.NodalStatementAtEveryPrime p) (hK : N.CoreStatement₂AtEveryPrime p)
    (hP : ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X), UniformWeights.HasHodgeTateMetabelianJets p X.ρ → N.Pts1AtEveryPrime A) : N.SmoothCurveGroupNoNodeAtEveryPrime p := by
  intro hp G1 H0 F _ _ _ _ _ _ ρ1 ρ g hg ha hX
  obtain ⟨X, A, φ, T, i, hφ, hle, hc, hM, hE, hg'⟩ := hC hp G1 H0 F ρ1 ρ g hg ha hX
  refine NS1_of_conj_equivariant φ hφ hle hc ?_
  by_contra hn
  obtain ⟨T', V, h1, h2, h3⟩ := hN X A hn
  have hD : T.D = ⊤ := eq_top_iff.2 fun d _ => show _ ∈ T.E from hE ▸ Subgroup.mem_top _
  exact hK X A T' V (hP X A hM)
    ⟨T, hT X A T hE hg', show IsOpen (T.D : Set X.F) by rw [hD]; exact isOpen_univ⟩ h2 h3 h1

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.CurveTowerFromActions
