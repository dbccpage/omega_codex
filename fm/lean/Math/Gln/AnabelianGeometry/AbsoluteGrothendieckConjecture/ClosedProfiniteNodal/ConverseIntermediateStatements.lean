import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.ConverseStatement

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt Edge GraphFieldBijection MkIso CarriesVertexGroupInducing)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsQuotE cu)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd MarkedFunctionFieldAction IdentifiesCurve Cmp Over grd IsEdgeExtension)
open AbsoluteGrothendieck.NodalCurveGraphOfGroups (ProfiniteInt₂ IsKummerCocycleAt Dat Real IsProfiniteFundamentalGroup ProfiniteVertexGroupsMarked Glued IsProfiniteMarkedCurveGroup)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section

def GraphFundamentalGroupExists₂ : Prop := ∀ (k n : ℕ) (S : NodalGraphShape k n) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v), n = 0 → IsStableConnectedShape S →
    ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
      (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), IsProfiniteFundamentalGroup y i t
def Type_Cut : Prop := ∀ (k n : ℕ) (S : NodalGraphShape k n) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), n = 0 → IsStableConnectedShape S → ProfiniteVertexGroupsMarked y α β → IsProfiniteFundamentalGroup y i t →
    ∃ (g : ℕ) (α' β' : Fin g → F) (x : Fin n → F), PreAll α' β' x ∧ 2 ≤ g ∧
      (∑ v : Fin (S.r + 1), S.gv v) + k = g + S.r ∧ ∀ j : Fin n, IsConj (i _ (y _ (S.fl j))) (x j)
def VertexGroupsInject₂ : Prop := ∀ (k n : ℕ) (S : NodalGraphShape k n) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), n = 0 → IsStableConnectedShape S → ProfiniteVertexGroupsMarked y α β → IsProfiniteFundamentalGroup y i t →
    ∀ v : Fin (S.r + 1), Function.Injective (i v)
def ImageGraphOfGroupsStatement : Prop := ∀ (k n : ℕ) (S : NodalGraphShape k n) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F) (x : Fin n → F), n = 0 → IsStableConnectedShape S → ProfiniteVertexGroupsMarked y α β → IsProfiniteFundamentalGroup y i t →
    (∀ v : Fin (S.r + 1), Function.Injective (i v)) → (∀ j : Fin n, IsConj (i _ (y _ (S.fl j))) (x j)) →
    HasHyperbolicVertexGroups (grd y α β i t).gr x ∧ PresAll (grd y α β i t).gr
variable (p : ℕ) [Fact p.Prime]
def Fix_Cut : Prop := Rig_Cut p → ImageGraphOfGroupsStatement → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (k n : ℕ) (S : NodalGraphShape k n) (B : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (B v)] [∀ v : Fin (S.r + 1), TopologicalSpace (B v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (B v)] [∀ v : Fin (S.r + 1), CompactSpace (B v)]
    [∀ v : Fin (S.r + 1), T2Space (B v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (B v)]
    (pr : ∀ v : Fin (S.r + 1), B v →* Γ) (y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker)
    (Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e)))
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (i : ∀ v : Fin (S.r + 1), (pr v).ker →* π.ker) (t : Fin k → π.ker)
    (J : ∀ v : Fin (S.r + 1), B v →* E) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → (pr v).ker) (g : ℕ)
    (α' β' : Fin g → π.ker) (x : Fin n → π.ker) (ε : ℕ+ → Qb p) (h : Fin (S.r + 1) → ProfiniteInt₂ˣ)
    (C : ∀ v : Fin (S.r + 1), Cv p (pr v).ker (B v) (S.Fa v)), n = 0 → IsStableConnectedShape S → IsCompatiblePrimitiveRootSystem₃ ε →
    (∀ v : Fin (S.r + 1), IsProfiniteMarkedCurveGroup (pr v) (C v) ε (y v) (h v) (α v) (β v) (S.ev v)) → Glued pr y Q π i t J →
    (∀ v : Fin (S.r + 1), Function.Injective (i v)) → PreAll α' β' x → 2 ≤ g →
    (∑ v : Fin (S.r + 1), S.gv v) + k = g + S.r → (∀ j : Fin n, IsConj (i _ (y _ (S.fl j))) (x j)) →
    IsClosedSurfaceGroupExtension p π α' β' x ∧ Nod p π x g (grd y α β i t).gr ∧ E1 (grd y α β i t).gr = ⊤ ∧
      ∀ v : Fin (S.r + 1), Function.Injective (J v) ∧ (J v).range = VertexStabiliser₂ (grd y α β i t).gr v
def Re_Cut : Prop := Stab_Cut p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (k n : ℕ) (S : NodalGraphShape k n) (B : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (B v)] [∀ v : Fin (S.r + 1), TopologicalSpace (B v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (B v)] [∀ v : Fin (S.r + 1), CompactSpace (B v)]
    [∀ v : Fin (S.r + 1), T2Space (B v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (B v)]
    (pr : ∀ v : Fin (S.r + 1), B v →* Γ) (y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker)
    (Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e)))
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (i : ∀ v : Fin (S.r + 1), (pr v).ker →* π.ker) (t : Fin k → π.ker)
    (J : ∀ v : Fin (S.r + 1), B v →* E) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → (pr v).ker) (g : ℕ)
    (α' β' : Fin g → π.ker) (x : Fin n → π.ker)
    (δ : Dat p Γ S) (ε : ℕ+ → Qb p) (C : ∀ v : Fin (S.r + 1), Cv p (pr v).ker (B v) (S.Fa v))
    (ψ : ∀ v : Fin (S.r + 1), (C v).M ≃+* (δ.X v).M), IsCompatiblePrimitiveRootSystem₃ ε →
    (∀ v : Fin (S.r + 1), IsProfiniteMarkedCurveGroup (pr v) (C v) ε (y v) (δ.h v) (α v) (β v) (S.ev v) ∧ IdentifiesCurve (C v) (δ.X v) (pr v) (ψ v)) →
    (∀ e : Fin k, IsEdgeExtension (pr _) (pr _) (y _ (S.ft e)) (y _ (S.fo e)) (Q e) ∧
      ∃ (O1 : ValuationSubring (Fx (C (S.vt e)).π)) (O2 : ValuationSubring (Fx (C (S.vo e)).π))
        (κ1 : B (S.vt e) → ProfiniteInt₂) (κ2 : B (S.vo e) → ProfiniteInt₂),
        (C _).IsPlaceWithCyclicStabiliser (pr _).ker.subtype (S.ft e) (y _ (S.ft e)) O1 ∧ (C _).IsPlaceWithCyclicStabiliser (pr _).ker.subtype (S.fo e) (y _ (S.fo e)) O2 ∧
        IsKummerCocycleAt (C _) ε O1 ((ψ _).symm (δ.s _ (S.ft e))) κ1 ∧ IsKummerCocycleAt (C _) ε O2 ((ψ _).symm (δ.s _ (S.fo e))) κ2 ∧
        ∀ η ∈ Q e, δ.θ e (pr _ η.1) = δ.h (S.vt e) * κ1 η.1 + δ.h (S.vo e) * κ2 η.2) →
    Glued pr y Q π i t J → (∀ v : Fin (S.r + 1), Function.Injective (i v)) → IsClosedSurfaceGroupExtension p π α' β' x →
    Nod p π x g (grd y α β i t).gr →
    (∀ v : Fin (S.r + 1), Function.Injective (J v) ∧ (J v).range = VertexStabiliser₂ (grd y α β i t).gr v) →
    ∃ C' : Cvs (grd y α β i t).gr, Real (grd y α β i t) C' ε δ

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
