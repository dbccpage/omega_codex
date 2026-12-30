import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GaloisActionStatement

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt Edge GraphFieldBijection MkIso CarriesVertexGroupInducing)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsOpenNormalInExtension IsQuotE)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl ActsOnSecondHomologyBy IsContinuousIsoOver)
open AbsoluteGrothendieck.LevelTreeComparison (Op cj)
open AbsoluteGrothendieck.NodalCurveGraphOfGroups (ProfiniteInt₂ PwA ProfinitePowInjective PreservesVertexGroupsAndFlagPowers IsRigidProfiniteGraph chA chF IsCurveStabilizerProfinite IsThicknessClass DIs)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def IsClosedSurfaceGroupExtension₂ (π : E →* Γ) {g : ℕ} (α β : Fin g → π.ker) : Prop :=
  IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Continuous π ∧ Function.Surjective π ∧ 2 ≤ g ∧ PreAll α β (nl π.ker)
def IsClosedSurfaceExtensionInertiaOnH2 (π : E →* Γ) {g : ℕ} (α β : Fin g → π.ker) : Prop := IsClosedSurfaceGroupExtension₂ p π α β ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π ∧
  (∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : E, (π e : padicAbsGaloisGroup p) ∈ U →
    (π e : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → ActsOnSecondHomologyBy p (ProfiniteSurfaceLocalTheorem.tp α) (ProfiniteSurfaceLocalTheorem.tp β) (MulAut.conjNormal e) (MarkedGraphOfGroups.chE π e)) ∧
  ProfiniteSurfaceLocalTheorem.Cof p (fun _ _ _ _ _ π1 => NodalSurfaceGroup.Circ π1) π
def Can (π : E →* Γ) {k n : ℕ} (x : Fin n → π.ker) (G : CuspidalGraphOfGroups π.ker k n) : Prop := ∀ N : Subgroup π.ker, IsOpenNormalInExtension p π N →
  (∀ W : Subgroup π.ker, W ∈ ClosedGroupLevels.LevelVertices₂ π x N ↔ ∃ (v : Fin (G.r + 1)) (f : π.ker), W = (cj f (G.D v) ⊓ N) ⊔ Op p N) ∧
  ∀ C : Subgroup π.ker, C ∈ ClosedGroupLevels.LevelEdges₂ π x N ↔ ∃ (e : Fin k) (f : π.ker), C = (cj f (Cyc (G.c e)) ⊓ N) ⊔ Op p N
def LeglessNodalConclusion (π : E →* Γ) {k : ℕ} (g : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) : Prop := 0 < k ∧ ProfiniteNodalTheorem.Nod p π (nl π.ker) g G
end

structure LevelProperties₂ : Prop where
  lvl : ClosedGroupLevels.LevelTrees p
  one : ClosedGroupLevels.OneCaseStatement p
  tw : ClosedGroupLevels.TwistedConjugationAction p
  cmp : ClosedGroupLevels.TreeComparison p
  towerComparison₅ : ClosedGroupLevels.TowerComparison p
  rh : ClosedGroupLevels.RiemannHurwitzFormula p
  un : ClosedGroupLevels.LevelExtensionStatement p
  nde : ClosedGroupLevels.LevelNodeIffTree p
  below : ClosedGroupLevels.NodeBelowLevel p
  nodeAboveLevel₂ : ClosedGroupLevels.NodeAboveLevel p
  f : ClosedGroupLevels.AuxiliaryLevelStatement p

def ClosedNodalTheorem : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker),
    IsClosedSurfaceExtensionInertiaOnH2 p π α β → ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0), LeglessNodalConclusion p π g G
def ClosedNodalTheoremWithLevels : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker),
    IsClosedSurfaceExtensionInertiaOnH2 p π α β → ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0), LeglessNodalConclusion p π g G ∧ Can p π (nl π.ker) G
def ClosedNodalTheoremCofinalNodes : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker),
    ClosedGroupLevels.IsClosedSurfaceWeightExtension p π α β (nl π.ker) → ClosedGroupLevels.HoldsOnCofinalNormalSubgroups π → ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0), LeglessNodalConclusion p π g G ∧ Can p π (nl π.ker) G
def ClosedVertexRigidity : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker)
    (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (ε : ℕ+ → Qb p), IsClosedSurfaceGroupExtension₂ p π α β → LeglessNodalConclusion p π g G → IsCompatiblePrimitiveRootSystem₃ ε → IsRigidProfiniteGraph G ∧
      (∀ e : E, ∃ (u : ProfiniteInt₂ˣ) (I : CuspidalGraphOfGroups.Iso G G), PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e) u I ∧ (e ∈ E1 G → (u : ProfiniteInt₂) = chF π e) ∧
        ∀ (u' : ProfiniteInt₂) (I' : CuspidalGraphOfGroups.Iso G G), PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e) u' I' → u' = u) ∧
      ∃ (C : Cvs G) (h : Fin (G.r + 1) → ProfiniteInt₂ˣ), IsCurveStabilizerProfinite C ε h
def ClosedTreeFunctoriality : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker)
    (Γ' : Subgroup (padicAbsGaloisGroup p)) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ') (g' : ℕ) (α' β' : Fin g' → π'.ker)
    (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (G' : CuspidalGraphOfGroups π'.ker k' 0) (Θ : E ≃* E') (φ : π.ker ≃* π'.ker),
    IsClosedSurfaceGroupExtension₂ p π α β → IsClosedSurfaceGroupExtension₂ p π' α' β' → LeglessNodalConclusion p π g G → Can p π (nl π.ker) G → LeglessNodalConclusion p π' g' G' → Can p π' (nl π'.ker) G' →
    Continuous Θ → (∀ y : π.ker, (φ y : E') = Θ y) → ∃ (u : ProfiniteInt₂ˣ) (I : CuspidalGraphOfGroups.Iso G G'), PreservesVertexGroupsAndFlagPowers G G' φ u I
def ClosedActionOnUnionOfTowers : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker)
    (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (ε : ℕ+ → Qb p)
    (C : Cvs G) (h : Fin (G.r + 1) → ProfiniteInt₂ˣ), IsClosedSurfaceGroupExtension₂ p π α β → LeglessNodalConclusion p π g G → IsCompatiblePrimitiveRootSystem₃ ε →
    IsCurveStabilizerProfinite C ε h → ∀ (e : E) (v w : Fin (G.r + 1)), (∀ d : π.ker, d ∈ G.D v ↔ MulAut.conjNormal e d ∈ G.D w) →
      (∀ (u : ProfiniteInt₂) (I : CuspidalGraphOfGroups.Iso G G), PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e) u I → h v * u = h w * chF π e) ∧
      ∃ T : Fx (C v).π ≃+* Fx (C w).π, (C v).SemiT (C w) (π e) T ∧
        (∀ (γ : VertexStabiliser₂ G v) (γ' : VertexStabiliser₂ G w), (γ' : E) = e * γ * e⁻¹ → (C v).ConjugatesAction (C w) T γ γ') ∧
        ∀ T1 : Fx (C v).π ≃+* Fx (C w).π, (C v).SemiT (C w) (π e) T1 → (∀ (d : G.D v) (d' : G.D w),
          ((d' : π.ker) : E) = e * (d : π.ker) * e⁻¹ → (C v).ConjugatesAction (C w) T1 (inc G v d) (inc G w d')) → T1 = T
def ThirdAuxiliaryStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker)
    (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (ε : ℕ+ → Qb p)
    (C : Cvs G) (h : Fin (G.r + 1) → ProfiniteInt₂ˣ), IsClosedSurfaceGroupExtension₂ p π α β → LeglessNodalConclusion p π g G → IsCompatiblePrimitiveRootSystem₃ ε →
    IsCurveStabilizerProfinite C ε h → ∀ (v w : Fin (G.r + 1)) (b1 : FlagAtVertex G v) (b2 : FlagAtVertex G w) (t : π.ker), Edge G b1.1 b2.1 t →
      St G b1.1 ≤ VertexStabiliser₂ G v ∧ (∀ γ : E, γ ∈ St G b1.1 ↔ (t : E)⁻¹ * γ * t ∈ St G b2.1) ∧
      (St G b1.1).map π = (E1 G).map π ∧ St G b1.1 ⊓ π.ker = (Cyc (G.y b1.1)).map π.ker.subtype ∧
      (∃ s : (C v).M, (C v).Par b1 s) ∧ ∀ (s1 : (C v).M) (s2 : (C w).M), (C v).Par b1 s1 → (C w).Par b2 s2 →
        (∃ θ : E → ProfiniteInt₂, IsThicknessClass C ε h b1 b2 t s1 s2 θ) ∧ ∀ θ : E → ProfiniteInt₂, IsThicknessClass C ε h b1 b2 t s1 s2 θ →
          ContinuousOn θ (St G b1.1) ∧ (∀ γ ∈ St G b1.1, ∀ γ' ∈ St G b1.1, θ (γ * γ') = θ γ + chF π γ * θ γ') ∧
          (∀ d ∈ Cyc (G.y b1.1), θ d = 0) ∧ ∀ θ' : E → ProfiniteInt₂, IsThicknessClass C ε h b1 b2 t s1 s2 θ' →
            ∃ m : ProfiniteInt₂, ∀ γ ∈ St G b1.1, θ' γ - θ γ = (chF π γ - 1) * m
def ClosedNodalIsomorphismsFixedGraph : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker)
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ) (α' β' : Fin g' → π'.ker)
    (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (G' : CuspidalGraphOfGroups π'.ker k' 0)
    (ε : ℕ+ → Qb p) (C : Cvs G) (C' : Cvs G') (h : Fin (G.r + 1) → ProfiniteInt₂ˣ) (h' : Fin (G'.r + 1) → ProfiniteInt₂ˣ),
    IsClosedSurfaceGroupExtension₂ p π α β → IsClosedSurfaceGroupExtension₂ p π' α' β' → LeglessNodalConclusion p π g G → Can p π (nl π.ker) G → LeglessNodalConclusion p π' g' G' → Can p π' (nl π'.ker) G' →
    IsCompatiblePrimitiveRootSystem₃ ε → IsCurveStabilizerProfinite C ε h → IsCurveStabilizerProfinite C' ε h' → E1 G = ⊤ → E1 G' = ⊤ →
    (∀ Θ : E ≃* E', IsContinuousIsoOver π π' Θ → ∃! x : GraphFieldBijection C C' × ProfiniteInt₂ˣ,
      DIs x.1 ε (fun v : Fin (G.r + 1) => x.2 * h v) h' ∧ x.1.Ind Θ) ∧
    ∀ (δ : GraphFieldBijection C C') (u : ProfiniteInt₂ˣ), DIs δ ε (fun v : Fin (G.r + 1) => u * h v) h' → ∃ Θ : E ≃* E', IsContinuousIsoOver π π' Θ ∧ δ.Ind Θ ∧
      ∀ Θ1 : E ≃* E', IsContinuousIsoOver π π' Θ1 → (δ.Ind Θ1 ↔ ∃ f : π'.ker, ∀ e : E, Θ1 e = f * Θ e * (f : E')⁻¹)
def ClosedActionOnDatum : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker)
    (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (ε : ℕ+ → Qb p)
    (C : Cvs G) (h : Fin (G.r + 1) → ProfiniteInt₂ˣ), IsClosedSurfaceGroupExtension₂ p π α β → LeglessNodalConclusion p π g G → IsCompatiblePrimitiveRootSystem₃ ε →
    IsCurveStabilizerProfinite C ε h → ∀ s : Γ, ∃ (u : ProfiniteInt₂ˣ) (I : CuspidalGraphOfGroups.Iso G G) (A : ∀ v : Fin (G.r + 1), (C v).M ≃+* (C (I.σ v)).M),
      (∀ e : E, π e = s → PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e) u I) ∧
      (∀ v : Fin (G.r + 1), (h v : ProfiniteInt₂) * u = h (I.σ v) * chA p s ∧ (∃ e : E, π e = s ∧ CarriesVertexGroupInducing C e v (I.σ v) (A v)) ∧
        (∀ (e : E) (w : Fin (G.r + 1)) (B : (C v).M ≃+* (C w).M), π e = s → CarriesVertexGroupInducing C e v w B → w = I.σ v ∧ HEq B (A v)) ∧
        ∀ (b : FlagAtVertex G v) (b' : FlagAtVertex G (I.σ v)), b'.1 = I.τ b.1 → ∀ z : (C v).M,
          z ∈ ((C v).b b).1 ↔ A v z ∈ ((C (I.σ v)).b b').1) ∧
      ∀ (v w : Fin (G.r + 1)) (b1 : FlagAtVertex G v) (b2 : FlagAtVertex G w) (t : π.ker) (b1' : FlagAtVertex G (I.σ v))
        (b2' : FlagAtVertex G (I.σ w)) (t' : π.ker) (s1 : (C v).M) (s2 : (C w).M) (θ θ' : E → ProfiniteInt₂),
        Edge G b1.1 b2.1 t → Edge G b1'.1 b2'.1 t' → b1'.1 = I.τ b1.1 → (C v).Par b1 s1 → (C w).Par b2 s2 →
        IsThicknessClass C ε h b1 b2 t s1 s2 θ → IsThicknessClass C ε h b1' b2' t' (A v s1) (A w s2) θ' →
        ∃ m : ProfiniteInt₂, ∀ γ ∈ St G b1.1, ∀ γ' ∈ St G b1'.1, π γ' = s * π γ * s⁻¹ →
          θ' γ' - u * θ γ = (chF π γ - 1) * m
def ClosedNodalIsomorphisms : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker)
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ) (α' β' : Fin g' → π'.ker)
    (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (G' : CuspidalGraphOfGroups π'.ker k' 0)
    (ε : ℕ+ → Qb p) (C : Cvs G) (C' : Cvs G') (h : Fin (G.r + 1) → ProfiniteInt₂ˣ) (h' : Fin (G'.r + 1) → ProfiniteInt₂ˣ),
    IsClosedSurfaceGroupExtension₂ p π α β → IsClosedSurfaceGroupExtension₂ p π' α' β' → LeglessNodalConclusion p π g G → Can p π (nl π.ker) G → LeglessNodalConclusion p π' g' G' → Can p π' (nl π'.ker) G' →
    IsCompatiblePrimitiveRootSystem₃ ε → IsCurveStabilizerProfinite C ε h → IsCurveStabilizerProfinite C' ε h' →
    (∀ Θ : E ≃* E', IsContinuousIsoOver π π' Θ → ∃! x : GraphFieldBijection C C' × ProfiniteInt₂ˣ,
      DIs x.1 ε (fun v : Fin (G.r + 1) => x.2 * h v) h' ∧ x.1.Eqv ∧ x.1.Ind Θ) ∧
    ∀ (δ : GraphFieldBijection C C') (u : ProfiniteInt₂ˣ), DIs δ ε (fun v : Fin (G.r + 1) => u * h v) h' → δ.Eqv →
      ∃ Θ : E ≃* E', IsContinuousIsoOver π π' Θ ∧ δ.Ind Θ ∧
        ∀ Θ1 : E ≃* E', IsContinuousIsoOver π π' Θ1 → (δ.Ind Θ1 ↔ ∃ f : π'.ker, ∀ e : E, Θ1 e = f * Θ e * (f : E')⁻¹)

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
