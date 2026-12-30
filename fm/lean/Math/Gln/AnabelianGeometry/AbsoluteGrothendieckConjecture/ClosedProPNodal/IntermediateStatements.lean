import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.LocalToGlobalStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionStatements

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd Dat Real IsProPFundamentalGroup ProPUniversalProperty ProPVertexGroupsMarked grd Glued IsEdgeExtension IsProPMarkedCurveGroup IdentifiesCurve NSv Coc)
open AbsoluteGrothendieck.MarkedExtensionEquivalence (Fam Mor GaloisNodalDatum Keeps IsMor RealizesGaloisNodalDatum LcS CarriesThicknessClassesToTwists KummerClassesCorrespond Std cor graphOfGroupsMap₂ Emb)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl ActsOnSecondHomologyBy IsInertiaCyclotomicSurfaceExtension IsCyclotomicSurfaceExtension HasNode Circ IsContinuousIsoOver)
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Typ_Cut : Prop := p ≠ 2 → ∀ (k : ℕ) (S : NodalGraphShape k 0) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), IsStableConnectedLegless S → ProPVertexGroupsMarked p y α β → ProP p F → IsProPFundamentalGroup p y i t →
    ∃ (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), SurfSys p ⊤ g a b ∧ (∑ v : Fin (S.r + 1), S.gv v) + k = g + S.r
def Inj_Cut : Prop := p ≠ 2 → ∀ (k : ℕ) (S : NodalGraphShape k 0) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F) (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)),
    IsStableConnectedLegless S → ProPVertexGroupsMarked p y α β → ProP p F → IsProPFundamentalGroup p y i t → SurfSys p ⊤ g a b →
    (∑ v : Fin (S.r + 1), S.gv v) + k = g + S.r → ∀ v : Fin (S.r + 1), Function.Injective (i v)
def HT_Cut : Prop := p ≠ 2 → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g : ℕ)
    (α β : Fin g → (⊤ : Subgroup F)) (m : ℕ) (A : Fin m → Subgroup F) (f : Fin m → H0 → F),
    IsOpen (H0 : Set (padicInertiaSubgroup p)) → ProP p F → isJointlyContinuousAction p H0 F ρ → SurfSys p ⊤ g α β → InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ α β →
    (∀ (a : Fin m) (σ τ : H0), f a (σ * τ) = f a σ * ρ σ (f a τ)) →
    (∀ (a : Fin m) (σ : H0), ∀ d ∈ A a, f a σ * ρ σ d * (f a σ)⁻¹ ∈ A a) →
    (∀ (a : Fin m) (φ : A a → ℂ_[p]), isContinuousHomToCp p (A a) φ → φ ∈ Submodule.span ℂ_[p]
      {ψ : A a → ℂ_[p] | isContinuousHomToCp p (A a) ψ ∧ ∃ w : ℤ, (w = 0 ∨ w = 1) ∧ ∀ (σ : H0) (d d' : A a),
        (d' : F) = f a σ * ρ σ d * (f a σ)⁻¹ →
          ψ d' = chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ^ w * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • ψ d}) →
    (∀ l : F → ℤ_[p], IsHom p ⊤ l → (∀ a : Fin m, ∀ d ∈ A a, l d = 0) → ∀ (σ : H0) (z : F), l (ρ σ z) = l z) →
    ∀ φ : (⊤ : Subgroup F) → ℂ_[p], isContinuousHomToCp p ⊤ φ → φ ∈ Submodule.span ℂ_[p]
      {ψ : (⊤ : Subgroup F) → ℂ_[p] | ∃ w : ℤ, (w = 0 ∨ w = 1) ∧ isCyclotomicEigenHom p ρ ⊤ H0 w ψ}
def GluedExtensionWeights : Prop := HT_Cut p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (k : ℕ) (S : NodalGraphShape k 0) (B : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (B v)] [∀ v : Fin (S.r + 1), TopologicalSpace (B v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (B v)] [∀ v : Fin (S.r + 1), CompactSpace (B v)]
    [∀ v : Fin (S.r + 1), T2Space (B v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (B v)]
    (pr : ∀ v : Fin (S.r + 1), B v →* Γ) (y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker)
    (Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e)))
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (i : ∀ v : Fin (S.r + 1), (pr v).ker →* π.ker) (t : Fin k → π.ker)
    (J : ∀ v : Fin (S.r + 1), B v →* E) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → (pr v).ker) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)),
    (∀ v : Fin (S.r + 1), Hyp p (pr v) (α v) (β v) fun j : Fin (S.nv v) => y v (S.ev v j)) →
    (∀ e : Fin k, IsEdgeExtension (pr _) (pr _) (y _ (S.ft e)) (y _ (S.fo e)) (Q e)) → Glued pr y Q π i t J →
    (∀ v : Fin (S.r + 1), Function.Injective (i v)) → SurfSys p ⊤ g a b →
    (grd y α β i t).gr.Good p (nl π.ker) g → IsCyclotomicSurfaceExtension p π a b
def Nod_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0), IsCyclotomicSurfaceExtension p π a b → G.Good p (nl π.ker) g →
    E1 G = ⊤ → (∀ v : Fin (G.r + 1), NSv p π (G.D v) (G.z v)) → Nodes π (nl π.ker) G.c
def Re_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (k : ℕ) (S : NodalGraphShape k 0) (B : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (B v)] [∀ v : Fin (S.r + 1), TopologicalSpace (B v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (B v)] [∀ v : Fin (S.r + 1), CompactSpace (B v)]
    [∀ v : Fin (S.r + 1), T2Space (B v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (B v)]
    (pr : ∀ v : Fin (S.r + 1), B v →* Γ) (y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker)
    (Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e)))
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (i : ∀ v : Fin (S.r + 1), (pr v).ker →* π.ker) (t : Fin k → π.ker)
    (J : ∀ v : Fin (S.r + 1), B v →* E) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → (pr v).ker) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker))
    (δ : Dat p Γ S) (ε : ℕ → Qb p) (C : ∀ v : Fin (S.r + 1), Cv p (pr v).ker (B v) (S.Fa v))
    (ψ : ∀ v : Fin (S.r + 1), (C v).M ≃+* (δ.X v).M), CurveSurfaceGroup.Eps p ε →
    (∀ v : Fin (S.r + 1), IsProPMarkedCurveGroup (pr v) (C v) ε (y v) (δ.h v) (α v) (β v) (S.ev v) ∧ IdentifiesCurve (C v) (δ.X v) (pr v) (ψ v)) →
    (∀ e : Fin k, IsEdgeExtension (pr _) (pr _) (y _ (S.ft e)) (y _ (S.fo e)) (Q e) ∧
      ∃ (O1 : ValuationSubring (Fx (C (S.vt e)).π)) (O2 : ValuationSubring (Fx (C (S.vo e)).π))
        (κ1 : B (S.vt e) → ℤ_[p]) (κ2 : B (S.vo e) → ℤ_[p]),
        (C _).IsPlaceWithCyclicStabiliser (pr _).ker.subtype (S.ft e) (y _ (S.ft e)) O1 ∧ (C _).IsPlaceWithCyclicStabiliser (pr _).ker.subtype (S.fo e) (y _ (S.fo e)) O2 ∧
        (C _).Kap ε O1 ((ψ _).symm (δ.s _ (S.ft e))) κ1 ∧ (C _).Kap ε O2 ((ψ _).symm (δ.s _ (S.fo e))) κ2 ∧
        ∀ η ∈ Q e, δ.θ e (pr _ η.1) = δ.h (S.vt e) * κ1 η.1 + δ.h (S.vo e) * κ2 η.2) →
    Glued pr y Q π i t J → (∀ v : Fin (S.r + 1), Function.Injective (i v)) → IsCyclotomicSurfaceExtension p π a b →
    (grd y α β i t).gr.Good p (nl π.ker) g → Nodes π (nl π.ker) (grd y α β i t).gr.c →
    ∃ C' : Cvs (grd y α β i t).gr, Real (grd y α β i t) C' ε δ
def ClassConditionEquivalence : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (a' b' : Fin g' → (⊤ : Subgroup π'.ker)) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (G' : CuspidalGraphOfGroups π'.ker k' 0)
    (ε : ℕ → Qb p) (C : Cvs G) (C' : Cvs G') (h : Fin (G.r + 1) → ℤ_[p]ˣ) (h' : Fin (G'.r + 1) → ℤ_[p]ˣ)
    (δ : GraphFieldBijection C C') (σ : padicAbsGaloisGroup p) (u : ℤ_[p]ˣ) (s : ∀ v : Fin (G.r + 1), FlagAtVertex G v → (C v).M)
    (s' : ∀ v : Fin (G'.r + 1), FlagAtVertex G' v → (C' v).M) (θ : Fin k → padicAbsGaloisGroup p → ℤ_[p]) (θ' : Fin k' → padicAbsGaloisGroup p → ℤ_[p]),
    IsCyclotomicSurfaceExtension p π a b → IsCyclotomicSurfaceExtension p π' a' b' → G.Good p (nl π.ker) g → Nodes π (nl π.ker) G.c → G'.Good p (nl π'.ker) g' → Nodes π' (nl π'.ker) G'.c →
    CurveSurfaceGroup.Eps p ε → HasCurveVertexStabilisers C ε h → HasCurveVertexStabilisers C' ε h' → (∀ τ : padicAbsGaloisGroup p, τ ∈ cor G ↔ σ * τ * σ⁻¹ ∈ cor G') →
    LcS δ σ (fun v : Fin (G.r + 1) => u * h v) h' → Std C ε (fun v : Fin (G.r + 1) => u * h v) s θ →
    Std C' ε h' s' θ' → (CarriesThicknessClassesToTwists δ σ ε (fun v : Fin (G.r + 1) => u * h v) h' ↔
      KummerClassesCorrespond δ σ ε (fun v : Fin (G.r + 1) => u * h v) s s' θ θ')
def StabiliserIsomorphismsGlue₂ : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (a' b' : Fin g' → (⊤ : Subgroup π'.ker)) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (G' : CuspidalGraphOfGroups π'.ker k' 0)
    (I : CuspidalGraphOfGroups.Iso G G') (Θ : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' (I.σ v))
    (φ : ∀ v : Fin (G.r + 1), G.D v ≃* G'.D (I.σ v)) (s : Fin k → π'.ker) (σ : padicAbsGaloisGroup p) (u : ℤ_[p]ˣ),
    IsCyclotomicSurfaceExtension p π a b → IsCyclotomicSurfaceExtension p π' a' b' → G.Good p (nl π.ker) g → Nodes π (nl π.ker) G.c → G'.Good p (nl π'.ker) g' → Nodes π' (nl π'.ker) G'.c →
    E1 G = ⊤ → E1 G' = ⊤ → (∀ τ : padicAbsGaloisGroup p, τ ∈ Γ ↔ σ * τ * σ⁻¹ ∈ Γ) →
    (∀ v : Fin (G.r + 1), Continuous (Θ v) ∧ Continuous (φ v) ∧
      (∀ γ : VertexStabiliser₂ G v, (π' (Θ v γ) : padicAbsGaloisGroup p) = σ * π γ * σ⁻¹) ∧
      (∀ d : G.D v, Θ v (inc G v d) = inc G' (I.σ v) (φ v d)) ∧
      ∀ (b : FlagAtVertex G v) (b' : FlagAtVertex G' (I.σ v)), b'.1 = I.τ b.1 →
        ∃ d : G'.D (I.σ v), IsPadicPower₄ p (yAt G' (I.σ v) b') u (d⁻¹ * φ v (yAt G v b) * d)) →
    (∀ (e : Fin k) (γ : VertexStabiliser₂ G (G.vt e)) (η : VertexStabiliser₂ G (G.vo e)), (γ : E) ∈ St G (Sum.inl (e, true)) →
      (η : E) = (G.t e : E)⁻¹ * γ * G.t e → (Θ _ γ : E') = s e * Θ _ η * (s e : E')⁻¹) →
    ∃ (Ψ : E ≃* E') (q : Fin (G.r + 1) → π'.ker), Continuous Ψ ∧
      (∀ e : E, (π' (Ψ e) : padicAbsGaloisGroup p) = σ * π e * σ⁻¹) ∧
      ∀ (v : Fin (G.r + 1)) (γ : VertexStabiliser₂ G v), Ψ γ = q v * Θ v γ * (q v : E')⁻¹
def SemilinearIsomorphismIsInduced : Prop := StabiliserIsomorphismsGlue₂ p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (a' b' : Fin g' → (⊤ : Subgroup π'.ker)) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (G' : CuspidalGraphOfGroups π'.ker k' 0)
    (ε : ℕ → Qb p) (C : Cvs G) (C' : Cvs G') (h : Fin (G.r + 1) → ℤ_[p]ˣ) (h' : Fin (G'.r + 1) → ℤ_[p]ˣ)
    (δ : GraphFieldBijection C C') (σ : padicAbsGaloisGroup p),
    IsCyclotomicSurfaceExtension p π a b → IsCyclotomicSurfaceExtension p π' a' b' → G.Good p (nl π.ker) g → Nodes π (nl π.ker) G.c → G'.Good p (nl π'.ker) g' → Nodes π' (nl π'.ker) G'.c →
    CurveSurfaceGroup.Eps p ε → HasCurveVertexStabilisers C ε h → HasCurveVertexStabilisers C' ε h' → E1 G = ⊤ → E1 G' = ⊤ →
    (∀ τ : padicAbsGaloisGroup p, τ ∈ Γ ↔ σ * τ * σ⁻¹ ∈ Γ) → LcS δ σ h h' → CarriesThicknessClassesToTwists δ σ ε h h' →
    ∃ (Θ : E ≃* E') (φ : π.ker ≃* π'.ker), Continuous Θ ∧ (∀ e : E, (π' (Θ e) : padicAbsGaloisGroup p) = σ * π e * σ⁻¹) ∧
      (∀ y : π.ker, (φ y : E') = Θ y) ∧ δ.Ind Θ ∧ G.NatBy p G' φ (chG p σ) δ.I
def InducingIsoUniqueUpToInner : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)) (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (a' b' : Fin g' → (⊤ : Subgroup π'.ker)) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) (G' : CuspidalGraphOfGroups π'.ker k' 0)
    (ε : ℕ → Qb p) (C : Cvs G) (C' : Cvs G') (h : Fin (G.r + 1) → ℤ_[p]ˣ) (h' : Fin (G'.r + 1) → ℤ_[p]ˣ)
    (δ : GraphFieldBijection C C') (σ : padicAbsGaloisGroup p) (Θ Θ1 : E ≃* E'),
    IsCyclotomicSurfaceExtension p π a b → IsCyclotomicSurfaceExtension p π' a' b' → G.Good p (nl π.ker) g → Nodes π (nl π.ker) G.c → G'.Good p (nl π'.ker) g' → Nodes π' (nl π'.ker) G'.c →
    CurveSurfaceGroup.Eps p ε → HasCurveVertexStabilisers C ε h → HasCurveVertexStabilisers C' ε h' → Continuous Θ → Continuous Θ1 →
    (∀ e : E, (π' (Θ e) : padicAbsGaloisGroup p) = σ * π e * σ⁻¹) → (∀ e : E, (π' (Θ1 e) : padicAbsGaloisGroup p) = σ * π e * σ⁻¹) →
    δ.Ind Θ → δ.Ind Θ1 → ∃ f : π'.ker, ∀ e : E, Θ1 e = f * Θ e * (f : E')⁻¹
def Tr_Cut : Prop := p ≠ 2 → ∀ (Γ Γ1 : Subgroup (padicAbsGaloisGroup p)) (E0 : Type) [Group E0] [TopologicalSpace E0] [IsTopologicalGroup E0] [CompactSpace E0] [T2Space E0]
    [TotallyDisconnectedSpace E0] (π0 : E0 →* Γ1) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (J : E0 →* E) (g k : ℕ)
    (a b : Fin g → (⊤ : Subgroup π0.ker)) (a' b' : Fin g → (⊤ : Subgroup π.ker)) (S : NodalGraphShape k 0) (A : Grd π0.ker S) (φ : π0.ker ≃* π.ker),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Emb π0 π J → (∀ y : π0.ker, (φ y : E) = J y) → IsCyclotomicSurfaceExtension p π0 a b →
    A.gr.Good p (nl π0.ker) g → Nodes π0 (nl π0.ker) A.gr.c →
    (∀ i : Fin g, (a' i : π.ker) = φ (a i) ∧ (b' i : π.ker) = φ (b i)) →
    (∀ e : E, ∃ I : CuspidalGraphOfGroups.Iso (graphOfGroupsMap₂ A φ).gr (graphOfGroupsMap₂ A φ).gr,
      (graphOfGroupsMap₂ A φ).gr.NatBy p (graphOfGroupsMap₂ A φ).gr (MulAut.conjNormal e) (chE π e) I) →
    IsCyclotomicSurfaceExtension p π a' b' ∧
      (graphOfGroupsMap₂ A φ).gr.Good p (nl π.ker) g ∧ Nodes π (nl π.ker) (graphOfGroupsMap₂ A φ).gr.c
def CurvesPassToLargerExtension₂ : Prop := p ≠ 2 → ∀ (Γ Γ1 : Subgroup (padicAbsGaloisGroup p)) (E0 : Type) [Group E0] [TopologicalSpace E0] [IsTopologicalGroup E0] [CompactSpace E0] [T2Space E0]
    [TotallyDisconnectedSpace E0] (π0 : E0 →* Γ1) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (J : E0 →* E) (g k : ℕ)
    (a b : Fin g → (⊤ : Subgroup π0.ker)) (a' b' : Fin g → (⊤ : Subgroup π.ker)) (S : NodalGraphShape k 0) (A : Grd π0.ker S) (φ : π0.ker ≃* π.ker)
    (ε : ℕ → Qb p) (C : Cvs A.gr) (h : Fin (S.r + 1) → ℤ_[p]ˣ),
    Emb π0 π J → (∀ y : π0.ker, (φ y : E) = J y) → IsCyclotomicSurfaceExtension p π0 a b → A.gr.Good p (nl π0.ker) g → Nodes π0 (nl π0.ker) A.gr.c →
    IsCyclotomicSurfaceExtension p π a' b' →
    (graphOfGroupsMap₂ A φ).gr.Good p (nl π.ker) g → Nodes π (nl π.ker) (graphOfGroupsMap₂ A φ).gr.c →
    CurveSurfaceGroup.Eps p ε → HasCurveVertexStabilisers C ε h → E1 A.gr = ⊤ → E1 (graphOfGroupsMap₂ A φ).gr = J.range →
    (∀ (v : Fin (S.r + 1)) (z : E0), z ∈ VertexStabiliser₂ A.gr v ↔ J z ∈ VertexStabiliser₂ (graphOfGroupsMap₂ A φ).gr v) ∧
    ∃ (C' : Cvs (graphOfGroupsMap₂ A φ).gr) (ψ : ∀ v : Fin (S.r + 1), (C v).M ≃+* (C' v).M)
      (T : ∀ v : Fin (S.r + 1), Fx (C v).π ≃+* Fx (C' v).π), HasCurveVertexStabilisers C' ε h ∧
      (∀ v : Fin (S.r + 1), ProPCurveIsomorphisms.Semi p 1 (ψ v) ∧ (C v).OverT (C' v) (ψ v) (T v) ∧
        (∀ (γ : VertexStabiliser₂ A.gr v) (γ' : VertexStabiliser₂ (graphOfGroupsMap₂ A φ).gr v), (γ' : E) = J γ → (C v).ConjugatesAction (C' v) (T v) γ γ') ∧
        ∀ (c : S.Fa v) (z : (C v).M), z ∈ ((C v).b c).1 ↔ ψ v z ∈ ((C' v).b c).1) ∧
      ∀ (e : Fin k) (s1 : (C (S.vt e)).M) (s2 : (C (S.vo e)).M) (θ : E0 → ℤ_[p]) (θ' : E → ℤ_[p]),
        (∀ z : E0, θ' (J z) = θ z) → IsThicknessCharacter C ε h (S.ft e) (S.fo e) (A.t e) s1 s2 θ →
        IsThicknessCharacter C' ε h (S.ft e) (S.fo e) ((graphOfGroupsMap₂ A φ).t e) (ψ _ s1) (ψ _ s2) θ'

end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal
