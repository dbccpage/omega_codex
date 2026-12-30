import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitExtensions.SemidirectProduct

namespace AbsoluteGrothendieck.SmoothCurveNoNode
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Two_Cut : Prop := ConnectingDifferentialProperties p → ∀ (X : Ctx p) (A : Arith X) (T : FinitelyRamifiedTower A), Leg T.toPre0 → Node T.toPre0 →
    ∃ N0 : Subgroup X.F, IsOpen (N0 : Set X.F) ∧
      ∀ N : Subgroup X.F, IsOpen (N : Set X.F) → N ≤ N0 → TowerFormsPoints.Two T.toPre0 N
def Emb_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 : Fin X.n) (T : Pre A) (T' : FinitelyRamifiedTower A), 2 ≤ X.n →
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → T.Full → Leg T'.toPre0 → Node T'.toPre0 →
    ∃ θ : T.KK →ₐ[Qb p] T'.KK, ∀ d ∈ T'.D, ∀ z : T.KK, θ (T.a d z) = T'.a d (θ z)
def Fin_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (T T' : Pre0 A) (θ : T.KK →ₐ[Qb p] T'.KK), T.Full →
    (∀ d ∈ T'.D, ∀ z : T.KK, θ (T.a d z) = T'.a d (θ z)) → ¬ Node T'
def Vtx_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) [IsTopologicalGroup (galoisSemidirect A.ρ1)] [CompactSpace (galoisSemidirect A.ρ1)]
    [T2Space (galoisSemidirect A.ρ1)] [TotallyDisconnectedSpace (galoisSemidirect A.ρ1)] (k : ℕ) (G : MarkedGraphOfGroups.CuspidalGraphOfGroups (galoisSemidirectRight A.ρ1).ker k X.n)
    (ε : ℕ → Qb p) (C : MarkedGraphOfGroups.Cvs G) (h : Fin (G.r + 1) → ℤ_[p]ˣ), k ≠ 0 →
    G.Good p (fun c : Fin X.n => semidirectKernelEquiv A.ρ1 (X.x c)) X.g → IsOpen (MarkedGraphOfGroups.E1 G : Set (galoisSemidirect A.ρ1)) →
    (∀ v : Fin (G.r + 1), (MarkedGraphOfGroups.VertexStabiliser₂ G v).map (galoisSemidirectRight A.ρ1) = (MarkedGraphOfGroups.E1 G).map (galoisSemidirectRight A.ρ1) ∧
      MarkedGraphOfGroups.VertexStabiliser₂ G v ⊓ (galoisSemidirectRight A.ρ1).ker = (G.D v).map (galoisSemidirectRight A.ρ1).ker.subtype) →
    CurveSurfaceGroup.Eps p ε → MarkedGraphOfGroups.HasCurveVertexStabilisers C ε h → ∃ T : FinitelyRamifiedTower A, Leg T.toPre0 ∧ Node T.toPre0

section
variable {p} {Γ G3 : Subgroup (padicAbsGaloisGroup p)} {E F : Type} [Group E] [TopologicalSpace E] [Group F] [TopologicalSpace F]
def Sct (π : E →* Γ) (j : F ≃* π.ker) (ρ3 : G3 →* MulAut F) : Prop :=
  IsOpen (G3 : Set (padicAbsGaloisGroup p)) ∧ Continuous j ∧ ∃ s : G3 →* E, Continuous s ∧
    (∀ σ : G3, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = σ) ∧
    ∀ (σ : G3) (v : F), ((j (ρ3 σ v) : π.ker) : E) = s σ * (j v : π.ker) * (s σ)⁻¹
end
def NoStableClassFormsEquivalent : Prop := ∀ (Γ G3 : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (π : E →* Γ) (j : F ≃* π.ker)
    (ρ3 : G3 →* MulAut F) (n : ℕ) (x : Fin n → F), Continuous π → Sct π j ρ3 →
    (ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (fun c : Fin n => j (x c)) ↔ NoStableNoncuspidalProcyclic p ρ3 x)
def ExtensionHypothesisOfSection : Prop := ∀ (Γ G3 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (π : E →* Γ) (j : F ≃* π.ker)
    (ρ3 : G3 →* MulAut F) (ρ : H0 →* MulAut F), Continuous π → Sct π j ρ3 → CurveSurfaceGroup.Act p ρ3 ρ → HasHodgeTateHomology ρ3 → OnlyWeightsZeroOne p ρ →
    CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π
def Hyp_Cut : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g n : ℕ)
    (α β : Fin g → F) (x : Fin n → F), ProP p F → MarkSys p α β x → Ext p ρ1 ρ x → HasHodgeTateHomology ρ1 → OnlyWeightsZeroOne p ρ →
    ∃ (_ : IsTopologicalGroup (galoisSemidirect ρ1)) (_ : CompactSpace (galoisSemidirect ρ1)) (_ : T2Space (galoisSemidirect ρ1))
      (_ : TotallyDisconnectedSpace (galoisSemidirect ρ1)), Sct (galoisSemidirectRight ρ1) (semidirectKernelEquiv ρ1) ρ1 ∧
      MarkedGraphOfGroups.Hyp p (galoisSemidirectRight ρ1) (fun i : Fin g => semidirectKernelEquiv ρ1 (α i)) (fun i : Fin g => semidirectKernelEquiv ρ1 (β i))
        fun c : Fin n => semidirectKernelEquiv ρ1 (x c)
def Red_Cut : Prop := ∀ (X Y : Ctx p) (A : Arith X) (B : Arith Y) (ι : Y.F →* X.F), ProPCurveIsomorphisms.IsOpenNormalSubgroupWithCusps A B ι →
    NoStableNoncuspidalProcyclic p B.ρ1 Y.x → NoStableNoncuspidalProcyclic p A.ρ1 X.x
def CurveGroupHasMarkedSection : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ) (x : Fin n → π.ker),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    CrossedProductExtension.IsCurveE p π.ker.subtype π x g → CrossedProductExtension.IsMarkedExtension p π x ∧
    ∃ (G3 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (ρ3 : G3 →* MulAut π.ker) (ρ : H0 →* MulAut π.ker),
      Sct π (MulEquiv.refl π.ker) ρ3 ∧ CurveSurfaceGroup.Act p ρ3 ρ ∧ IsCurve1 p ρ3 x g
def CoreStatement₂ : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 : Fin X.n) (T : Pre A),
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → T.Full → NoStableNoncuspidalProcyclic p A.ρ1 X.x

end
end AbsoluteGrothendieck.SmoothCurveNoNode
