import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Defs

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt Edge GraphFieldBijection MkIso CarriesVertexGroupInducing)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA MkAll cu)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups MarkedSurfaceExtensionHypotheses Nod Can WeightAndNoNodeAtSmallLevels)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd MarkedFunctionFieldAction IdentifiesCurve Cmp Over grd IsEdgeExtension)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CyclotomicCharacterLaws : Prop := (∀ (σ : padicAbsGaloisGroup p) (a : ProfiniteInt₂), IsChi p σ a ↔ a = chA p σ) ∧ chA p 1 = 1 ∧
  (∀ σ τ : padicAbsGaloisGroup p, chA p (σ * τ) = chA p σ * chA p τ) ∧ Continuous (chA p)
def PadicPowers : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (y : F),
    (∀ u : ProfiniteInt₂, ∃! w : F, PwA y u w) ∧ (∀ w : F, w ∈ Cyc y ↔ ∃ u : ProfiniteInt₂, PwA y u w) ∧
    ∀ (u : ProfiniteInt₂) (w : F), PwA y u w ↔ ∀ (N : Subgroup F) (m : ℕ+), N.Normal → IsOpen (N : Set F) → y ^ (m : ℕ) ∈ N →
      w * (y ^ ex u m)⁻¹ ∈ N
def SpecialCaseStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n),
    IsAffineMarkedExtension p π α β x → Nod p π x g G → CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π ∧ Can p π x G
def GraphVertexProperties : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (ε : ℕ+ → Qb p),
    MarkedSurfaceExtensionHypotheses p π α β x → Nod p π x g G → IsCompatiblePrimitiveRootSystem₃ ε → IsRigidProfiniteGraph G ∧
      (∀ e : E, ∃ I : CuspidalGraphOfGroups.Iso G G, Legs I ∧ PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e) (chF π e) I) ∧
      (∃ (C : Cvs G) (h : Fin (G.r + 1) → ProfiniteInt₂ˣ), IsCurveStabilizerProfinite C ε h) ∧ (g = 0 → E1 G = ⊤)
def FunAuxiliaryStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker)
    (Γ' : Subgroup (padicAbsGaloisGroup p)) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ') (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (G' : CuspidalGraphOfGroups π'.ker k' n)
    (Θ : E ≃* E') (φ : π.ker ≃* π'.ker) (u : ProfiniteInt₂ˣ), MarkedSurfaceExtensionHypotheses p π α β x → MarkedSurfaceExtensionHypotheses p π' α' β' x' →
    Nod p π x g G → Can p π x G → Nod p π' x' g' G' → Can p π' x' G' → Continuous Θ →
    (∀ y : π.ker, (φ y : E') = Θ y) → MkA x x' φ u → ∃ I : CuspidalGraphOfGroups.Iso G G', Legs I ∧ PreservesVertexGroupsAndFlagPowers G G' φ u I
def ActionOnUnionOfTowers : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (ε : ℕ+ → Qb p)
    (C : Cvs G) (h : Fin (G.r + 1) → ProfiniteInt₂ˣ), MarkedSurfaceExtensionHypotheses p π α β x → Nod p π x g G → IsCompatiblePrimitiveRootSystem₃ ε →
    IsCurveStabilizerProfinite C ε h → ∀ (e : E) (v w : Fin (G.r + 1)), (∀ d : π.ker, d ∈ G.D v ↔ MulAut.conjNormal e d ∈ G.D w) →
      h w = h v ∧ ∃ T : Fx (C v).π ≃+* Fx (C w).π, (C v).SemiT (C w) (π e) T ∧
        (∀ (γ : VertexStabiliser₂ G v) (γ' : VertexStabiliser₂ G w), (γ' : E) = e * γ * e⁻¹ → (C v).ConjugatesAction (C w) T γ γ') ∧
        ∀ T1 : Fx (C v).π ≃+* Fx (C w).π, (C v).SemiT (C w) (π e) T1 → (∀ (d : G.D v) (d' : G.D w),
          ((d' : π.ker) : E) = e * (d : π.ker) * e⁻¹ → (C v).ConjugatesAction (C w) T1 (inc G v d) (inc G w d')) → T1 = T
def KummerCocycleProperties : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (J : Type) (C : Cv p F E J) (ε : ℕ+ → Qb p)
    (ι : F →* E) (pr : E →* padicAbsGaloisGroup p) (y : J → F) (h : ProfiniteInt₂ˣ) (g : ℕ) (c : J), IsMaximalUnramifiedTower C ε ι pr y h g → IsCompatiblePrimitiveRootSystem₃ ε →
    ι.range = pr.ker → ProfinitePowInjective (y c) → (∀ d : F, Cyc (d * y c * d⁻¹) = Cyc (y c) → d ∈ Cyc (y c)) →
    (∃ s : C.M, C.Par c s) ∧ (∃! O : ValuationSubring (Fx C.π), C.IsPlaceWithCyclicStabiliser ι c (y c) O) ∧
    ∀ O : ValuationSubring (Fx C.π), C.IsPlaceWithCyclicStabiliser ι c (y c) O →
      (∀ e : E, C.KeepsValuationSubring O e ↔ e ∈ Subgroup.normalizer ((Cyc (y c)).map ι : Set E)) ∧
      ∀ s : C.M, C.Par c s → (∃ κ : E → ProfiniteInt₂, IsKummerCocycleAt C ε O s κ) ∧ ∀ κ : E → ProfiniteInt₂, IsKummerCocycleAt C ε O s κ →
        ContinuousOn κ {e : E | C.KeepsValuationSubring O e} ∧
        (∀ e e' : E, C.KeepsValuationSubring O e → C.KeepsValuationSubring O e' → κ (e * e') = κ e + chA p (pr e) * κ e') ∧
        (∀ (a : ProfiniteInt₂) (w : F), PwA (y c) a w → h * κ (ι w) = a) ∧
        ∀ (s' : C.M) (κ' : E → ProfiniteInt₂) (ρ : ℕ+ → Qb p), C.Par c s' → IsKummerCocycleAt C ε O s' κ' →
          (C.b c).1.valuation (s' / s - algebraMap (Qb p) C.M (ρ 1)) < 1 → (∀ m m' : ℕ+, ρ (m * m') ^ (m' : ℕ) = ρ m) →
          ∃ a : ProfiniteInt₂, ∀ e : E, C.KeepsValuationSubring O e → ∀ m : ℕ+, pr e (ρ m) =
            ε m ^ ex (κ' e - κ e - (chA p (pr e) - 1) * a) m * ρ m
def EdgeThicknessClass₂ : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (ε : ℕ+ → Qb p)
    (C : Cvs G) (h : Fin (G.r + 1) → ProfiniteInt₂ˣ), MarkedSurfaceExtensionHypotheses p π α β x → Nod p π x g G → IsCompatiblePrimitiveRootSystem₃ ε →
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
    MarkedSurfaceExtensionHypotheses p π α β x → MarkedSurfaceExtensionHypotheses p π' α' β' x' → Nod p π x g G → Can p π x G → Nod p π' x' g' G' → Can p π' x' G' →
    IsCompatiblePrimitiveRootSystem₃ ε → IsCurveStabilizerProfinite C ε h → IsCurveStabilizerProfinite C' ε h' → E1 G = ⊤ → E1 G' = ⊤ →
    (∀ Θ : E ≃* E', MkIso π π' x x' Θ → ∃! δ : GraphFieldBijection C C', DIs δ ε h h' ∧ δ.Ind Θ) ∧
    ∀ δ : GraphFieldBijection C C', DIs δ ε h h' → ∃ Θ : E ≃* E', MkIso π π' x x' Θ ∧ δ.Ind Θ ∧
      ∀ Θ1 : E ≃* E', MkIso π π' x x' Θ1 → (δ.Ind Θ1 ↔ ∃ f : π'.ker, ∀ e : E, Θ1 e = f * Θ e * (f : E')⁻¹)
def ActionOnCurveDatum : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (ε : ℕ+ → Qb p)
    (C : Cvs G) (h : Fin (G.r + 1) → ProfiniteInt₂ˣ), MarkedSurfaceExtensionHypotheses p π α β x → Nod p π x g G → IsCompatiblePrimitiveRootSystem₃ ε →
    IsCurveStabilizerProfinite C ε h → ∀ s : Γ, ∃ (I : CuspidalGraphOfGroups.Iso G G) (A : ∀ v : Fin (G.r + 1), (C v).M ≃+* (C (I.σ v)).M), Legs I ∧
      (∀ v : Fin (G.r + 1), h (I.σ v) = h v ∧ (∃ e : E, π e = s ∧ CarriesVertexGroupInducing C e v (I.σ v) (A v)) ∧
        (∀ (e : E) (w : Fin (G.r + 1)) (B : (C v).M ≃+* (C w).M), π e = s → CarriesVertexGroupInducing C e v w B → w = I.σ v ∧ HEq B (A v)) ∧
        ∀ (b : FlagAtVertex G v) (b' : FlagAtVertex G (I.σ v)), b'.1 = I.τ b.1 → ∀ z : (C v).M,
          z ∈ ((C v).b b).1 ↔ A v z ∈ ((C (I.σ v)).b b').1) ∧
      ∀ (v w : Fin (G.r + 1)) (b1 : FlagAtVertex G v) (b2 : FlagAtVertex G w) (t : π.ker) (b1' : FlagAtVertex G (I.σ v))
        (b2' : FlagAtVertex G (I.σ w)) (t' : π.ker) (s1 : (C v).M) (s2 : (C w).M) (θ θ' : E → ProfiniteInt₂),
        Edge G b1.1 b2.1 t → Edge G b1'.1 b2'.1 t' → b1'.1 = I.τ b1.1 → (C v).Par b1 s1 → (C w).Par b2 s2 →
        IsThicknessClass C ε h b1 b2 t s1 s2 θ → IsThicknessClass C ε h b1' b2' t' (A v s1) (A w s2) θ' →
        ∃ m : ProfiniteInt₂, ∀ γ ∈ St G b1.1, ∀ γ' ∈ St G b1'.1, π γ' = s * π γ * s⁻¹ →
          θ' γ' - chA p s * θ γ = (chF π γ - 1) * m
def NodalIsomTheorem : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker)
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (G' : CuspidalGraphOfGroups π'.ker k' n)
    (ε : ℕ+ → Qb p) (C : Cvs G) (C' : Cvs G') (h : Fin (G.r + 1) → ProfiniteInt₂ˣ) (h' : Fin (G'.r + 1) → ProfiniteInt₂ˣ),
    MarkedSurfaceExtensionHypotheses p π α β x → MarkedSurfaceExtensionHypotheses p π' α' β' x' → Nod p π x g G → Can p π x G → Nod p π' x' g' G' → Can p π' x' G' →
    IsCompatiblePrimitiveRootSystem₃ ε → IsCurveStabilizerProfinite C ε h → IsCurveStabilizerProfinite C' ε h' →
    (∀ Θ : E ≃* E', MkIso π π' x x' Θ → ∃! δ : GraphFieldBijection C C', DIs δ ε h h' ∧ δ.Eqv ∧ δ.Ind Θ) ∧
    ∀ δ : GraphFieldBijection C C', DIs δ ε h h' → δ.Eqv → ∃ Θ : E ≃* E', MkIso π π' x x' Θ ∧ δ.Ind Θ ∧
      ∀ Θ1 : E ≃* E', MkIso π π' x x' Θ1 → (δ.Ind Θ1 ↔ ∃ f : π'.ker, ∀ e : E, Θ1 e = f * Θ e * (f : E')⁻¹)
def ProfiniteNodalDatumRealised : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (k n : ℕ) (S : NodalGraphShape k n) (δ : Dat p Γ S) (ε : ℕ+ → Qb p),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → S.IsStableConnectedWithLeg → δ.IsProfiniteNodalDatum → IsCompatiblePrimitiveRootSystem₃ ε →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker) (x : Fin n → π.ker)
      (A : Grd π.ker S) (C : Cvs A.gr), MarkedSurfaceExtensionHypotheses p π α β x ∧ Nod p π x g A.gr ∧ Can p π x A.gr ∧ E1 A.gr = ⊤ ∧
      Real A C ε δ
def MarkedExtensionHasNodalDatum : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (S : NodalGraphShape k n) (A : Grd π.ker S) (ε : ℕ+ → Qb p),
    MarkedSurfaceExtensionHypotheses p π α β x → Nod p π x g A.gr → E1 A.gr = ⊤ → IsCompatiblePrimitiveRootSystem₃ ε →
    S.IsStableConnectedWithLeg ∧ ∃ (C : Cvs A.gr) (δ : Dat p Γ S), δ.IsProfiniteNodalDatum ∧ Real A C ε δ
def LevelExtensionStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (S : NodalGraphShape k n) (S' : NodalGraphShape k' n) (A : Grd π.ker S)
    (A' : Grd π'.ker S') (ε : ℕ+ → Qb p) (C : Cvs A.gr) (C' : Cvs A'.gr) (δ : Dat p Γ S) (δ' : Dat p Γ S'),
    MarkedSurfaceExtensionHypotheses p π α β x → MarkedSurfaceExtensionHypotheses p π' α' β' x' → Nod p π x g A.gr → Can p π x A.gr → Nod p π' x' g' A'.gr → Can p π' x' A'.gr → E1 A.gr = ⊤ → E1 A'.gr = ⊤ → IsCompatiblePrimitiveRootSystem₃ ε → δ.IsProfiniteNodalDatum → δ'.IsProfiniteNodalDatum → Real A C ε δ →
    Real A' C' ε δ' → ((∃ Θ : E ≃* E', MkIso π π' x x' Θ) ↔ δ.Iso ε δ')
def ExistsCompleteCurveInstance : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (k n : ℕ) (S : NodalGraphShape k n) (h : Fin (S.r + 1) → ProfiniteInt₂ˣ)
    (θ : Fin k → Γ → ProfiniteInt₂), (∀ v : Fin (S.r + 1), S.gv v = 0) → (∀ e : Fin k, IsCyclotomicCocycleProfinite (θ e)) →
    ∃ δ : Dat p Γ S, δ.IsProfiniteNodalDatum ∧ δ.h = h ∧ δ.θ = θ
def NodalInstance : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (g n : ℕ), IsOpen (Γ : Set (padicAbsGaloisGroup p)) →
    (g = 1 ∧ n = 1 ∨ g = 0 ∧ n = 4) →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (α β : Fin g → π.ker) (x : Fin n → π.ker),
      MarkedSurfaceExtensionHypotheses p π α β x ∧ ¬ WeightAndNoNodeAtSmallLevels p π x ∧ ∃ G : CuspidalGraphOfGroups π.ker 1 n, Nod p π x g G ∧ Can p π x G

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
