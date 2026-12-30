import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataGaloisAction.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.StabiliserStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GaloisActionStatement

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd Dat Real IsProPFundamentalGroup ProPUniversalProperty ProPVertexGroupsMarked grd Glued IsEdgeExtension IsProPMarkedCurveGroup IdentifiesCurve NSv Coc)
open AbsoluteGrothendieck.MarkedExtensionEquivalence (Fam Mor GaloisNodalDatum Keeps IsMor RealizesGaloisNodalDatum LcS CarriesThicknessClassesToTwists KummerClassesCorrespond Std cor graphOfGroupsMap₂ Emb)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl ActsOnSecondHomologyBy IsInertiaCyclotomicSurfaceExtension IsCyclotomicSurfaceExtension HasNode Circ IsContinuousIsoOver)
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {p}
def IsStableConnectedLegless {k : ℕ} (S : NodalGraphShape k 0) : Prop := 0 < k ∧ (∀ v : Fin (S.r + 1), 3 ≤ 2 * S.gv v + S.nv v) ∧
  ∀ A : Set (Fin (S.r + 1)), 0 ∈ A → (∀ e : Fin k, S.vo e ∈ A ↔ S.vt e ∈ A) → ∀ v : Fin (S.r + 1), v ∈ A
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {k k' n : ℕ} {S : NodalGraphShape k n} {S' : NodalGraphShape k' n}
abbrev sc (δ : GaloisNodalDatum p Γ S) (u : ℤ_[p]ˣ) : GaloisNodalDatum p Γ S :=
  ⟨δ.X, δ.act, fun v : Fin (S.r + 1) => u * δ.h v, δ.s, fun (e : Fin k) (γ : Γ) => u * δ.θ e γ⟩
def IsMorU (ε : ℕ → Qb p) (δ : GaloisNodalDatum p Γ S) (δ' : GaloisNodalDatum p Γ S') (μ : Mor δ.X δ'.X) : Prop :=
  ∃ u : ℤ_[p]ˣ, IsMor ε (sc δ u) δ' μ
end

structure ClE (Γ : Subgroup (padicAbsGaloisGroup p)) where
  E : Type
  [i1 : Group E]
  [i2 : TopologicalSpace E]
  [i3 : IsTopologicalGroup E]
  [i4 : CompactSpace E]
  [i5 : T2Space E]
  [i6 : TotallyDisconnectedSpace E]
  π : E →* Γ
  g : ℕ
  a : Fin g → (⊤ : Subgroup π.ker)
  b : Fin g → (⊤ : Subgroup π.ker)
  hyp : IsCyclotomicSurfaceExtension p π a b
  node : HasNode π
attribute [instance] ClE.i1 ClE.i2 ClE.i3 ClE.i4 ClE.i5 ClE.i6

structure TwistedNodalLogPoint (Γ : Subgroup (padicAbsGaloisGroup p)) (ε : ℕ → Qb p) where
  k : ℕ
  S : NodalGraphShape k 0
  δ : GaloisNodalDatum p Γ S
  okS : IsStableConnectedLegless S
  ok : δ.IsTwistedLogPoint ε

def LeglessGraphFundamentalGroup : Prop := p ≠ 2 → ∀ (k : ℕ) (S : NodalGraphShape k 0) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v), IsStableConnectedLegless S → ProPVertexGroupsMarked p y α β →
    (∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
      (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), ProP p F ∧ IsProPFundamentalGroup p y i t) ∧
    ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), ProP p F → IsProPFundamentalGroup p y i t →
      (∀ v : Fin (S.r + 1), Function.Injective (i v)) ∧ ∃ (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)),
        SurfSys p ⊤ g a b ∧ (grd y α β i t).gr.Good p (nl F) g
def NodalExtensionExistsOfDatum : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (k : ℕ) (S : NodalGraphShape k 0) (δ : Dat p Γ S) (ε : ℕ → Qb p),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → IsStableConnectedLegless S → δ.IsFieldNodalDatum → CurveSurfaceGroup.Eps p ε →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (g : ℕ) (a b : Fin g → (⊤ : Subgroup π.ker))
      (A : Grd π.ker S) (C : Cvs A.gr), IsCyclotomicSurfaceExtension p π a b ∧ HasNode π ∧ A.gr.Good p (nl π.ker) g ∧
      Nodes π (nl π.ker) A.gr.c ∧ E1 A.gr = ⊤ ∧ Real A C ε δ
def ClosedGroupStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (k : ℕ) (S : NodalGraphShape k 0) (δ : GaloisNodalDatum p Γ S) (ε : ℕ → Qb p),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → IsStableConnectedLegless S → CurveSurfaceGroup.Eps p ε → δ.IsTwistedLogPoint ε →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (g : ℕ) (a b : Fin g → (⊤ : Subgroup π.ker))
      (A : Grd π.ker S) (C : Cvs A.gr) (ψ : ∀ v : Fin (S.r + 1), (C v).M ≃+* (δ.X v).M),
      IsCyclotomicSurfaceExtension p π a b ∧ HasNode π ∧ A.gr.Good p (nl π.ker) g ∧ Nodes π (nl π.ker) A.gr.c ∧
      (∀ e : E, e ∈ E1 A.gr ↔ π e ∈ δ.core) ∧ RealizesGaloisNodalDatum A C ε δ ψ
def ClosedExtensionHasDatum : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)) (k : ℕ) (S : NodalGraphShape k 0) (A : Grd π.ker S) (ε : ℕ → Qb p),
    IsCyclotomicSurfaceExtension p π a b → A.gr.Good p (nl π.ker) g → Nodes π (nl π.ker) A.gr.c → CurveSurfaceGroup.Eps p ε →
    IsStableConnectedLegless S ∧ ∃ (C : Cvs A.gr) (δ : GaloisNodalDatum p Γ S) (ψ : ∀ v : Fin (S.r + 1), (C v).M ≃+* (δ.X v).M),
      δ.IsTwistedLogPoint ε ∧ RealizesGaloisNodalDatum A C ε δ ψ
def ClosedDatumFullyFaithful : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker))
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (a' b' : Fin g' → (⊤ : Subgroup π'.ker)) (k k' : ℕ) (S : NodalGraphShape k 0) (S' : NodalGraphShape k' 0) (A : Grd π.ker S)
    (A' : Grd π'.ker S') (ε : ℕ → Qb p) (C : Cvs A.gr) (C' : Cvs A'.gr) (δ : GaloisNodalDatum p Γ S) (δ' : GaloisNodalDatum p Γ S')
    (ψ : ∀ v : Fin (S.r + 1), (C v).M ≃+* (δ.X v).M) (ψ' : ∀ v : Fin (S'.r + 1), (C' v).M ≃+* (δ'.X v).M),
    IsCyclotomicSurfaceExtension p π a b → IsCyclotomicSurfaceExtension p π' a' b' → A.gr.Good p (nl π.ker) g → Nodes π (nl π.ker) A.gr.c →
    A'.gr.Good p (nl π'.ker) g' → Nodes π' (nl π'.ker) A'.gr.c → CurveSurfaceGroup.Eps p ε → δ.IsTwistedLogPoint ε → δ'.IsTwistedLogPoint ε →
    RealizesGaloisNodalDatum A C ε δ ψ → RealizesGaloisNodalDatum A' C' ε δ' ψ' →
    (∀ Θ : E ≃* E', IsContinuousIsoOver π π' Θ → ∃! μ : Mor δ.X δ'.X, IsMorU ε δ δ' μ ∧ (μ.di C C' ψ ψ').Ind Θ) ∧
    ∀ μ : Mor δ.X δ'.X, IsMorU ε δ δ' μ → ∃ Θ : E ≃* E', IsContinuousIsoOver π π' Θ ∧ (μ.di C C' ψ ψ').Ind Θ ∧
      ∀ Θ1 : E ≃* E', IsContinuousIsoOver π π' Θ1 →
        ((μ.di C C' ψ ψ').Ind Θ1 ↔ ∃ f : π'.ker, ∀ e : E, Θ1 e = f * Θ e * (f : E')⁻¹)
def ClosedDataFormGroupoid : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (k k' k'' : ℕ) (S : NodalGraphShape k 0) (S' : NodalGraphShape k' 0) (S'' : NodalGraphShape k'' 0)
    (δ : GaloisNodalDatum p Γ S) (δ' : GaloisNodalDatum p Γ S') (δ'' : GaloisNodalDatum p Γ S'') (ε : ℕ → Qb p), IsOpen (Γ : Set (padicAbsGaloisGroup p)) →
    IsStableConnectedLegless S → IsStableConnectedLegless S' → IsStableConnectedLegless S'' → CurveSurfaceGroup.Eps p ε → δ.IsTwistedLogPoint ε → δ'.IsTwistedLogPoint ε → δ''.IsTwistedLogPoint ε → IsMorU ε δ δ (Mor.refl δ.X) ∧
    (∀ u : ℤ_[p]ˣ, (sc δ u).IsTwistedLogPoint ε) ∧ ∀ μ : Mor δ.X δ'.X,
      (∀ u u' : ℤ_[p]ˣ, IsMor ε (sc δ u) δ' μ → IsMor ε (sc δ u') δ' μ → u = u') ∧ (IsMorU ε δ δ' μ →
      (∃ ν : Mor δ'.X δ.X, IsMorU ε δ' δ ν ∧ μ.trans ν = Mor.refl δ.X ∧ ν.trans μ = Mor.refl δ'.X) ∧
      ∀ μ' : Mor δ'.X δ''.X, IsMorU ε δ' δ'' μ' → IsMorU ε δ δ'' (μ.trans μ'))
def ClosedNodalEquivalence : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (ε : ℕ → Qb p), IsOpen (Γ : Set (padicAbsGaloisGroup p)) →
    CurveSurfaceGroup.Eps p ε → ∃ (D : ClE p Γ → TwistedNodalLogPoint p Γ ε)
      (Φ : ∀ (X Y : ClE p Γ) (Θ : X.E ≃* Y.E), IsContinuousIsoOver X.π Y.π Θ → Mor (D X).δ.X (D Y).δ.X)
      (A : ∀ X : ClE p Γ, Grd X.π.ker (D X).S) (C : ∀ X : ClE p Γ, Cvs (A X).gr)
      (ψ : ∀ (X : ClE p Γ) (v : Fin ((D X).S.r + 1)), (C X v).M ≃+* ((D X).δ.X v).M),
      (∀ X : ClE p Γ, (A X).gr.Good p (nl X.π.ker) X.g ∧ Nodes X.π (nl X.π.ker) (A X).gr.c ∧
        RealizesGaloisNodalDatum (A X) (C X) ε (D X).δ (ψ X)) ∧
      (∀ (X Y : ClE p Γ) (Θ : X.E ≃* Y.E) (h : IsContinuousIsoOver X.π Y.π Θ), IsMorU ε (D X).δ (D Y).δ (Φ X Y Θ h) ∧
        ((Φ X Y Θ h).di (C X) (C Y) (ψ X) (ψ Y)).Ind Θ) ∧
      (∀ (X : ClE p Γ) (h : IsContinuousIsoOver X.π X.π (MulEquiv.refl X.E)), Φ X X _ h = Mor.refl _) ∧
      (∀ (X Y Z : ClE p Γ) (Θ : X.E ≃* Y.E) (Θ' : Y.E ≃* Z.E) (h : IsContinuousIsoOver X.π Y.π Θ)
        (h' : IsContinuousIsoOver Y.π Z.π Θ') (h'' : IsContinuousIsoOver X.π Z.π (Θ.trans Θ')),
        Φ X Z _ h'' = (Φ X Y Θ h).trans (Φ Y Z Θ' h')) ∧
      (∀ (X Y : ClE p Γ) (Θ Θ1 : X.E ≃* Y.E) (h : IsContinuousIsoOver X.π Y.π Θ) (h1 : IsContinuousIsoOver X.π Y.π Θ1),
        Φ X Y Θ1 h1 = Φ X Y Θ h ↔ ∃ f : Y.π.ker, ∀ e : X.E, Θ1 e = f * Θ e * (f : Y.E)⁻¹) ∧
      (∀ (X Y : ClE p Γ) (μ : Mor (D X).δ.X (D Y).δ.X), IsMorU ε (D X).δ (D Y).δ μ →
        ∃ (Θ : X.E ≃* Y.E) (h : IsContinuousIsoOver X.π Y.π Θ), Φ X Y Θ h = μ) ∧
      ∀ L : TwistedNodalLogPoint p Γ ε, ∃ (X : ClE p Γ) (μ : Mor (D X).δ.X L.δ.X), IsMorU ε (D X).δ L.δ μ
def NodeGivesCircleWithSection : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), IsCyclotomicSurfaceExtension p π a b → HasNode π → IsInertiaCyclotomicSurfaceExtension p π a b ∧ Circ π
def ClosedNodalExtensionsExist : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (g : ℕ), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → 2 ≤ g →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (a b : Fin g → (⊤ : Subgroup π.ker)),
      IsCyclotomicSurfaceExtension p π a b ∧ HasNode π ∧ IsInertiaCyclotomicSurfaceExtension p π a b ∧ Circ π
def GraphMovingGenusTwoExtension : Prop := p ≠ 2 →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* (⊤ : Subgroup (padicAbsGaloisGroup p))) (a b : Fin 2 → (⊤ : Subgroup π.ker))
      (G : CuspidalGraphOfGroups π.ker 2 0), IsCyclotomicSurfaceExtension p π a b ∧ HasNode π ∧ G.Good p (nl π.ker) 2 ∧ Nodes π (nl π.ker) G.c ∧ E1 G ≠ ⊤

end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal
