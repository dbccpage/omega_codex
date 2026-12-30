import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.OneCuspStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProducts

namespace AbsoluteGrothendieck.SmoothCurveNoNode
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Two_Cut_atEveryPrime : Prop := ConnectingDifferentialPropertiesAtEveryPrime p → ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : FinitelyRamifiedTowerAtEveryPrime A), LegAtEveryPrime T.toPre0AtEveryPrime → NodeAtEveryPrime T.toPre0AtEveryPrime →
    ∃ N0 : Subgroup X.F, IsOpen (N0 : Set X.F) ∧
      ∀ N : Subgroup X.F, IsOpen (N : Set X.F) → N ≤ N0 → TowerFormsPoints.TwoAtEveryPrime T.toPre0AtEveryPrime N

def Emb_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 : Fin X.n) (T : PreAtEveryPrime A) (T' : FinitelyRamifiedTowerAtEveryPrime A), 2 ≤ X.n →
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → T.Full → LegAtEveryPrime T'.toPre0AtEveryPrime → NodeAtEveryPrime T'.toPre0AtEveryPrime →
    ∃ θ : T.KK →ₐ[Qb p] T'.KK, ∀ d ∈ T'.D, ∀ z : T.KK, θ (T.a d z) = T'.a d (θ z)

def Fin_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T T' : Pre0AtEveryPrime A) (θ : T.KK →ₐ[Qb p] T'.KK), T.Full →
    (∀ d ∈ T'.D, ∀ z : T.KK, θ (T.a d z) = T'.a d (θ z)) → ¬ NodeAtEveryPrime T'

def Vtx_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) [IsTopologicalGroup (galoisSemidirect A.ρ1)] [CompactSpace (galoisSemidirect A.ρ1)]
    [T2Space (galoisSemidirect A.ρ1)] [TotallyDisconnectedSpace (galoisSemidirect A.ρ1)] (k : ℕ) (G : MarkedGraphOfGroups.CuspidalGraphOfGroups (galoisSemidirectRight A.ρ1).ker k X.n)
    (ε : ℕ → Qb p) (C : MarkedGraphOfGroups.Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), k ≠ 0 →
    G.Good p (fun c : Fin X.n => semidirectKernelEquiv A.ρ1 (X.x c)) X.g → IsOpen (MarkedGraphOfGroups.E1 G : Set (galoisSemidirect A.ρ1)) →
    (∀ v : Fin (G.r + 1), (MarkedGraphOfGroups.VertexStabiliser₂ G v).map (galoisSemidirectRight A.ρ1) = (MarkedGraphOfGroups.E1 G).map (galoisSemidirectRight A.ρ1) ∧
      MarkedGraphOfGroups.VertexStabiliser₂ G v ⊓ (galoisSemidirectRight A.ρ1).ker = (G.D v).map (galoisSemidirectRight A.ρ1).ker.subtype) →
    CurveSurfaceGroup.Eps p ε → MarkedGraphOfGroups.HasCurveVertexStabilisers C ε h → ∃ T : FinitelyRamifiedTowerAtEveryPrime A, LegAtEveryPrime T.toPre0AtEveryPrime ∧ NodeAtEveryPrime T.toPre0AtEveryPrime

def Red_Cut_atEveryPrime : Prop := ∀ (X Y : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (B : ArithAtEveryPrime Y) (ι : Y.F →* X.F), ProPCurveIsomorphisms.IsOpenNormalSubgroupWithCuspsAtEveryPrime A B ι →
    NoStableNoncuspidalProcyclic p B.ρ1 Y.x → NoStableNoncuspidalProcyclic p A.ρ1 X.x

def CoreStatement₂AtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 : Fin X.n) (T : PreAtEveryPrime A),
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → T.Full → NoStableNoncuspidalProcyclic p A.ρ1 X.x

end

end AbsoluteGrothendieck.SmoothCurveNoNode
