import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt Edge GraphFieldBijection MkIso CarriesVertexGroupInducing)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsQuotE cu)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups Perm prV yG)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd MarkedFunctionFieldAction IdentifiesCurve Cmp Over grd IsEdgeExtension)
open AbsoluteGrothendieck.NodalCurveGraphOfGroups (ProfiniteInt₂ PwA ProfinitePowInjective PreservesVertexGroupsAndFlagPowers IsRigidProfiniteGraph chA chF IsCurveStabilizerProfinite IsThicknessClass DIs Cusp_Cut Cov_Cut Lim_Cut H0_Cut)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section

def IsStableConnectedShape {k n : ℕ} (S : NodalGraphShape k n) : Prop := 0 < k ∧ (∀ v : Fin (S.r + 1), 3 ≤ 2 * S.gv v + S.nv v) ∧
  ∀ A : Set (Fin (S.r + 1)), 0 ∈ A → (∀ e : Fin k, S.vo e ∈ A ↔ S.vt e ∈ A) → ∀ v : Fin (S.r + 1), v ∈ A
def Con_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k n : ℕ) (S : NodalGraphShape k n) (A : Grd F S) (x : Fin n → F),
    n = 0 → 0 < k → HasHyperbolicVertexGroups A.gr x → PresAll A.gr → IsStableConnectedShape S ∧ ∀ v : Fin (S.r + 1), 1 ≤ S.nv v

variable (p : ℕ) [Fact p.Prime]
section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def IsClosedSurfaceGroupExtension (π : E →* Γ) {g n : ℕ} (α β : Fin g → π.ker) (x : Fin n → π.ker) : Prop :=
  IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Continuous π ∧ Function.Surjective π ∧ n = 0 ∧ 3 ≤ 2 * g + n ∧ PreAll α β x
def Nod (π : E →* Γ) {k n : ℕ} (x : Fin n → π.ker) (g : ℕ) (G : CuspidalGraphOfGroups π.ker k n) : Prop :=
  HasHyperbolicVertexGroups G x ∧ G.Conn p ∧ (G.Cnt g ∧ 0 < k) ∧ PresAll G ∧ NoInclusionsBetweenVertexGroups G.D ∧ Perm π G.vx G.D (fun b : GraphFlag k n => Cyc (G.y b)) ∧
  IsOpen (E1 G : Set E) ∧ (E1 G).Normal ∧
  (∀ v : Fin (G.r + 1), (VertexStabiliser₂ G v).map π = (E1 G).map π ∧ VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧
  ∀ v : Fin (G.r + 1), IsQuotE p (inc G v) (prV G v) (yG G v) (G.gv v) True
end

def Grp_In : Prop := p ≠ 2 → ∀ (k : ℕ) (S : NodalGraphShape k 0) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v), IsStableConnectedShape S → NodalDataConverse.ProPVertexGroupsMarked p y α β →
    (∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
      (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), ProP p F ∧ NodalDataConverse.IsProPFundamentalGroup p y i t) ∧
    ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), ProP p F → NodalDataConverse.IsProPFundamentalGroup p y i t →
      (∀ v : Fin (S.r + 1), Function.Injective (i v)) ∧ ∃ (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)),
        SurfSys p ⊤ g a b ∧ (grd y α β i t).gr.Good p (nl F) g
def Cpl_Cut : Prop := Con_Cut → p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (N : Subgroup F) (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1]
    (q : N →* F1) (k n : ℕ) (S : NodalGraphShape k n) (A : Grd N S) (x : Fin n → N), IsOpen (N : Set F) → ProfiniteSurfaceGroupLocal.Up p N q → n = 0 → 0 < k →
    HasHyperbolicVertexGroups A.gr x → PresAll A.gr →
    ∃ (g1 : ℕ) (α1 β1 : Fin g1 → F1) (x1 : Fin n → F1) (A1 : Grd F1 S) (d : GraphFlag k n → N), ProP p F1 ∧
      ClosedGroupLevels.IsClosedProPSurfacePresentation p α1 β1 x1 ∧ A1.gr.Good p x1 g1 ∧ A1.gr.Rig ∧
      (∀ w : Fin (S.r + 1), A1.D w = (A.D w).map q ∧ (∀ j : Fin (S.nv w), (A1.z w j : F1) = A1.y (S.ev w j).1) ∧
        ∀ u ∈ A.D w, q u = 1 ↔ CurveGroupIsomorphisms.InO p (A.D w) u) ∧
      (∀ b : GraphFlag k n, d b ∈ A.D (S.vx b) ∧ A1.y b = q (d b * A.y b * (d b)⁻¹)) ∧
      ∀ e : Fin k, A1.t e = q (d (Sum.inl (e, true)) * A.t e * (d (Sum.inl (e, false)))⁻¹)
def Rig_Cut : Prop := Cusp_Cut p → Con_Cut → Cov_Cut → Cpl_Cut p → p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (k n : ℕ) (G : CuspidalGraphOfGroups F k n) (x : Fin n → F), n = 0 → 0 < k → HasHyperbolicVertexGroups G x → PresAll G →
    IsRigidProfiniteGraph G ∧ G.Conn p ∧ ∀ v : Fin (G.r + 1), 1 ≤ G.nv v
def Stab_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n),
    IsClosedSurfaceGroupExtension p π α β x → Nod p π x g G → IsRigidProfiniteGraph G ∧ (∀ v : Fin (G.r + 1), 1 ≤ G.nv v) ∧
    (∀ e : E, ∃ (u : ProfiniteInt₂ˣ) (I : CuspidalGraphOfGroups.Iso G G), Legs I ∧ PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e) u I ∧ (e ∈ E1 G → (u : ProfiniteInt₂) = chF π e) ∧
      (e ∈ E1 G ↔ I.τ = Equiv.refl _)) ∧
    IsOpen (E1 G : Set E) ∧ (E1 G).Normal ∧ π.ker ≤ E1 G ∧
    (∀ v : Fin (G.r + 1), IsClosed (VertexStabiliser₂ G v : Set E) ∧ (VertexStabiliser₂ G v).map π = (E1 G).map π ∧
      VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧
    (∀ b : GraphFlag k n, IsClosed (St G b : Set E) ∧ St G b ≤ VertexStabiliser₂ G (G.vx b) ∧ (St G b).map π = (E1 G).map π ∧
      St G b ⊓ π.ker = (Cyc (G.y b)).map π.ker.subtype ∧ ProfinitePowInjective (G.y b) ∧
      (∀ γ ∈ St G b, PwA (G.y b) (chF π γ) (MulAut.conjNormal γ (G.y b))) ∧
      ∀ γ ∈ VertexStabiliser₂ G (G.vx b), ∃ d ∈ G.D (G.vx b), ((d : π.ker) : E)⁻¹ * γ ∈ St G b) ∧
    ∀ (b1 b2 : GraphFlag k n) (t : π.ker), Edge G b1 b2 t → t * G.y b2 * t⁻¹ * G.y b1 = 1 ∧
      ∀ γ : E, γ ∈ St G b1 ↔ (t : E)⁻¹ * γ * t ∈ St G b2
def Crv_Cut : Prop := Stab_Cut p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (ε : ℕ+ → Qb p),
    IsClosedSurfaceGroupExtension p π α β x → Nod p π x g G → IsCompatiblePrimitiveRootSystem₃ ε →
    ∃ (C : Cvs G) (h : Fin (G.r + 1) → ProfiniteInt₂ˣ), IsCurveStabilizerProfinite C ε h
def Inj_Cut : Prop := Stab_Cut p → Lim_Cut → H0_Cut p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (Θ : E ≃* E),
    IsClosedSurfaceGroupExtension p π α β x → Nod p π x g G → Continuous Θ → (∀ e : E, π (Θ e) = π e) →
    (∀ v : Fin (G.r + 1), ∃ f : π.ker, ∀ γ ∈ VertexStabiliser₂ G v, Θ γ = f * γ * (f : E)⁻¹) →
    ∃ f : π.ker, ∀ e : E, Θ e = f * e * (f : E)⁻¹
def Ext_Cut : Prop := Stab_Cut p → Lim_Cut → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker)
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (G' : CuspidalGraphOfGroups π'.ker k' n)
    (I : CuspidalGraphOfGroups.Iso G G') (Θ : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' (I.σ v))
    (φ : ∀ v : Fin (G.r + 1), G.D v ≃* G'.D (I.σ v)) (s : Fin k → π'.ker) (u : ProfiniteInt₂ˣ),
    IsClosedSurfaceGroupExtension p π α β x → IsClosedSurfaceGroupExtension p π' α' β' x' → Nod p π x g G → Nod p π' x' g' G' →
    E1 G = ⊤ → E1 G' = ⊤ → Legs I → (∀ v : Fin (G.r + 1), Continuous (Θ v) ∧ Continuous (φ v) ∧
      (∀ γ : VertexStabiliser₂ G v, π' (Θ v γ) = π γ) ∧ (∀ d : G.D v, Θ v (inc G v d) = inc G' (I.σ v) (φ v d)) ∧
      ∀ (b : FlagAtVertex G v) (b' : FlagAtVertex G' (I.σ v)), b'.1 = I.τ b.1 → 
        ∃ d : G'.D (I.σ v), PwA (yAt G' (I.σ v) b') u (d * φ v (yAt G v b) * d⁻¹)) →
    (∀ (e : Fin k) (γ : VertexStabiliser₂ G (G.vt e)) (η : VertexStabiliser₂ G (G.vo e)), (γ : E) ∈ St G (Sum.inl (e, true)) →
      (η : E) = (G.t e : E)⁻¹ * γ * G.t e → (Θ _ γ : E') = s e * Θ _ η * (s e : E')⁻¹) →
    ∃ (Ψ : E ≃* E') (q : Fin (G.r + 1) → π'.ker), MkIso π π' x x' Ψ ∧
      ∀ (v : Fin (G.r + 1)) (γ : VertexStabiliser₂ G v), Ψ γ = q v * Θ v γ * (q v : E')⁻¹
def StabiliserIsomorphismsGlue₃ : Prop := Stab_Cut p → Lim_Cut → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker)
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (G' : CuspidalGraphOfGroups π'.ker k' n)
    (I : CuspidalGraphOfGroups.Iso G G') (Θ : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' (I.σ v))
    (φ : ∀ v : Fin (G.r + 1), G.D v ≃* G'.D (I.σ v)) (s : Fin k → π'.ker) (u : ProfiniteInt₂ˣ),
    IsClosedSurfaceGroupExtension p π α β x → IsClosedSurfaceGroupExtension p π' α' β' x' → Nod p π x g G → Nod p π' x' g' G' →
    Legs I → (∀ v : Fin (G.r + 1), Continuous (Θ v) ∧ Continuous (φ v) ∧
      (∀ γ : VertexStabiliser₂ G v, π' (Θ v γ) = π γ) ∧ (∀ d : G.D v, Θ v (inc G v d) = inc G' (I.σ v) (φ v d)) ∧
      ∀ (b : FlagAtVertex G v) (b' : FlagAtVertex G' (I.σ v)), b'.1 = I.τ b.1 → 
        ∃ d : G'.D (I.σ v), PwA (yAt G' (I.σ v) b') u (d * φ v (yAt G v b) * d⁻¹)) →
    (∀ (e : Fin k) (γ : VertexStabiliser₂ G (G.vt e)) (η : VertexStabiliser₂ G (G.vo e)), (γ : E) ∈ St G (Sum.inl (e, true)) →
      (η : E) = (G.t e : E)⁻¹ * γ * G.t e → (Θ _ γ : E') = s e * Θ _ η * (s e : E')⁻¹) →
    ∃ (Ψ : E1 G ≃* E1 G') (q : Fin (G.r + 1) → π'.ker), Continuous Ψ ∧ (∀ e : E1 G, π' (Ψ e) = π e) ∧
      ∀ (v : Fin (G.r + 1)) (γ : VertexStabiliser₂ G v) (e : E1 G), (e : E) = γ → (Ψ e : E') = q v * Θ v γ * (q v : E')⁻¹
def FunAuxiliaryStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker)
    (Γ' : Subgroup (padicAbsGaloisGroup p)) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ') (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (G' : CuspidalGraphOfGroups π'.ker k' n)
    (Θ : E ≃* E') (φ : π.ker ≃* π'.ker), IsClosedSurfaceGroupExtension p π α β x → IsClosedSurfaceGroupExtension p π' α' β' x' →
    Nod p π x g G → Can p π x G → Nod p π' x' g' G' → Can p π' x' G' → Continuous Θ →
    (∀ y : π.ker, (φ y : E') = Θ y) → ∃ (u : ProfiniteInt₂ˣ) (I : CuspidalGraphOfGroups.Iso G G'), Legs I ∧ PreservesVertexGroupsAndFlagPowers G G' φ u I
def ActionOnUnionOfTowers : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (ε : ℕ+ → Qb p)
    (C : Cvs G) (h : Fin (G.r + 1) → ProfiniteInt₂ˣ), IsClosedSurfaceGroupExtension p π α β x → Nod p π x g G → IsCompatiblePrimitiveRootSystem₃ ε →
    IsCurveStabilizerProfinite C ε h → ∀ (e : E) (v w : Fin (G.r + 1)), (∀ d : π.ker, d ∈ G.D v ↔ MulAut.conjNormal e d ∈ G.D w) →
      (∀ (u : ProfiniteInt₂) (I : CuspidalGraphOfGroups.Iso G G), PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e) u I → h v * u = h w * chF π e) ∧
      ∃ T : Fx (C v).π ≃+* Fx (C w).π, (C v).SemiT (C w) (π e) T ∧
        (∀ (γ : VertexStabiliser₂ G v) (γ' : VertexStabiliser₂ G w), (γ' : E) = e * γ * e⁻¹ → (C v).ConjugatesAction (C w) T γ γ') ∧
        ∀ T1 : Fx (C v).π ≃+* Fx (C w).π, (C v).SemiT (C w) (π e) T1 → (∀ (d : G.D v) (d' : G.D w),
          ((d' : π.ker) : E) = e * (d : π.ker) * e⁻¹ → (C v).ConjugatesAction (C w) T1 (inc G v d) (inc G w d')) → T1 = T
def EdgeThicknessClassStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (ε : ℕ+ → Qb p)
    (C : Cvs G) (h : Fin (G.r + 1) → ProfiniteInt₂ˣ), IsClosedSurfaceGroupExtension p π α β x → Nod p π x g G → IsCompatiblePrimitiveRootSystem₃ ε →
    IsCurveStabilizerProfinite C ε h → ∀ (v w : Fin (G.r + 1)) (b1 : FlagAtVertex G v) (b2 : FlagAtVertex G w) (t : π.ker), Edge G b1.1 b2.1 t →
      St G b1.1 ≤ VertexStabiliser₂ G v ∧ (∀ γ : E, γ ∈ St G b1.1 ↔ (t : E)⁻¹ * γ * t ∈ St G b2.1) ∧
      (St G b1.1).map π = (E1 G).map π ∧ St G b1.1 ⊓ π.ker = (Cyc (G.y b1.1)).map π.ker.subtype ∧
      (∃ s : (C v).M, (C v).Par b1 s) ∧ ∀ (s1 : (C v).M) (s2 : (C w).M), (C v).Par b1 s1 → (C w).Par b2 s2 →
        (∃ θ : E → ProfiniteInt₂, IsThicknessClass C ε h b1 b2 t s1 s2 θ) ∧ ∀ θ : E → ProfiniteInt₂, IsThicknessClass C ε h b1 b2 t s1 s2 θ →
          ContinuousOn θ (St G b1.1) ∧ (∀ γ ∈ St G b1.1, ∀ γ' ∈ St G b1.1, θ (γ * γ') = θ γ + chF π γ * θ γ') ∧
          (∀ d ∈ Cyc (G.y b1.1), θ d = 0) ∧ ∀ θ' : E → ProfiniteInt₂, IsThicknessClass C ε h b1 b2 t s1 s2 θ' →
            ∃ m : ProfiniteInt₂, ∀ γ ∈ St G b1.1, θ' γ - θ γ = (chF π γ - 1) * m
def NodalIsomTheoremFixedGraph : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker)
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (G' : CuspidalGraphOfGroups π'.ker k' n)
    (ε : ℕ+ → Qb p) (C : Cvs G) (C' : Cvs G') (h : Fin (G.r + 1) → ProfiniteInt₂ˣ) (h' : Fin (G'.r + 1) → ProfiniteInt₂ˣ),
    IsClosedSurfaceGroupExtension p π α β x → IsClosedSurfaceGroupExtension p π' α' β' x' → Nod p π x g G → Can p π x G → Nod p π' x' g' G' → Can p π' x' G' →
    IsCompatiblePrimitiveRootSystem₃ ε → IsCurveStabilizerProfinite C ε h → IsCurveStabilizerProfinite C' ε h' → E1 G = ⊤ → E1 G' = ⊤ →
    (∀ Θ : E ≃* E', MkIso π π' x x' Θ → ∃! a : GraphFieldBijection C C' × ProfiniteInt₂ˣ,
      DIs a.1 ε (fun v : Fin (G.r + 1) => a.2 * h v) h' ∧ a.1.Ind Θ) ∧
    ∀ (δ : GraphFieldBijection C C') (u : ProfiniteInt₂ˣ), DIs δ ε (fun v : Fin (G.r + 1) => u * h v) h' → ∃ Θ : E ≃* E', MkIso π π' x x' Θ ∧ δ.Ind Θ ∧
      ∀ Θ1 : E ≃* E', MkIso π π' x x' Θ1 → (δ.Ind Θ1 ↔ ∃ f : π'.ker, ∀ e : E, Θ1 e = f * Θ e * (f : E')⁻¹)
def ActionOnCurveDatum : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (ε : ℕ+ → Qb p)
    (C : Cvs G) (h : Fin (G.r + 1) → ProfiniteInt₂ˣ), IsClosedSurfaceGroupExtension p π α β x → Nod p π x g G → IsCompatiblePrimitiveRootSystem₃ ε →
    IsCurveStabilizerProfinite C ε h → ∀ s : Γ, ∃ (u : ProfiniteInt₂ˣ) (I : CuspidalGraphOfGroups.Iso G G) (A : ∀ v : Fin (G.r + 1), (C v).M ≃+* (C (I.σ v)).M), Legs I ∧ 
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
def NodalIsomTheorem : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker)
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (G' : CuspidalGraphOfGroups π'.ker k' n)
    (ε : ℕ+ → Qb p) (C : Cvs G) (C' : Cvs G') (h : Fin (G.r + 1) → ProfiniteInt₂ˣ) (h' : Fin (G'.r + 1) → ProfiniteInt₂ˣ),
    IsClosedSurfaceGroupExtension p π α β x → IsClosedSurfaceGroupExtension p π' α' β' x' → Nod p π x g G → Can p π x G → Nod p π' x' g' G' → Can p π' x' G' →
    IsCompatiblePrimitiveRootSystem₃ ε → IsCurveStabilizerProfinite C ε h → IsCurveStabilizerProfinite C' ε h' →
    (∀ Θ : E ≃* E', MkIso π π' x x' Θ → ∃! a : GraphFieldBijection C C' × ProfiniteInt₂ˣ,
      DIs a.1 ε (fun v : Fin (G.r + 1) => a.2 * h v) h' ∧ a.1.Eqv ∧ a.1.Ind Θ) ∧
    ∀ (δ : GraphFieldBijection C C') (u : ProfiniteInt₂ˣ), DIs δ ε (fun v : Fin (G.r + 1) => u * h v) h' → δ.Eqv → ∃ Θ : E ≃* E', MkIso π π' x x' Θ ∧ δ.Ind Θ ∧
      ∀ Θ1 : E ≃* E', MkIso π π' x x' Θ1 → (δ.Ind Θ1 ↔ ∃ f : π'.ker, ∀ e : E, Θ1 e = f * Θ e * (f : E')⁻¹)

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
