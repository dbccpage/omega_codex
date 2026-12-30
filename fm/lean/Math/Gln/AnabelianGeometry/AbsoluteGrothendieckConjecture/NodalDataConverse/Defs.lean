import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GaloisActionStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Statement

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure NodalGraphShape (k n : ℕ) where
  r : ℕ
  vx : GraphFlag k n → Fin (r + 1)
  gv : Fin (r + 1) → ℕ
  nv : Fin (r + 1) → ℕ
  ev : ∀ v : Fin (r + 1), Fin (nv v) ≃ {b : GraphFlag k n // vx b = v}

namespace NodalGraphShape
variable {k n : ℕ} (S : NodalGraphShape k n)
abbrev Fa (v : Fin (S.r + 1)) : Type := {b : GraphFlag k n // S.vx b = v}
abbrev vo (e : Fin k) : Fin (S.r + 1) := S.vx (Sum.inl (e, false))
abbrev vt (e : Fin k) : Fin (S.r + 1) := S.vx (Sum.inl (e, true))
abbrev vl (j : Fin n) : Fin (S.r + 1) := S.vx (Sum.inr j)
abbrev fo (e : Fin k) : S.Fa (S.vo e) := ⟨Sum.inl (e, false), rfl⟩
abbrev ft (e : Fin k) : S.Fa (S.vt e) := ⟨Sum.inl (e, true), rfl⟩
abbrev fl (j : Fin n) : S.Fa (S.vl j) := ⟨Sum.inr j, rfl⟩
def IsStableConnectedWithLeg : Prop := 1 ≤ n ∧ (∀ v : Fin (S.r + 1), 3 ≤ 2 * S.gv v + S.nv v) ∧
  ∀ A : Set (Fin (S.r + 1)), 0 ∈ A → (∀ e : Fin k, S.vo e ∈ A ↔ S.vt e ∈ A) → ∀ v : Fin (S.r + 1), v ∈ A
end NodalGraphShape

structure Grd (F : Type) [Group F] {k n : ℕ} (S : NodalGraphShape k n) where
  D : Fin (S.r + 1) → Subgroup F
  y : GraphFlag k n → F
  hy : ∀ b : GraphFlag k n, y b ∈ D (S.vx b)
  t : Fin k → F
  α : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v
  β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v
  z : ∀ v : Fin (S.r + 1), Fin (S.nv v) → D v
abbrev Grd.gr {F : Type} [Group F] {k n : ℕ} {S : NodalGraphShape k n} (A : Grd F S) : CuspidalGraphOfGroups F k n :=
  ⟨S.r, A.D, S.vx, A.y, A.hy, A.t, S.gv, S.nv, A.α, A.β, A.z, S.ev⟩
theorem gr_onto {F : Type} [Group F] {k n : ℕ} (G : CuspidalGraphOfGroups F k n) : ∃ (S : NodalGraphShape k n) (A : Grd F S), A.gr = G :=
  ⟨⟨G.r, G.vx, G.gv, G.nv, G.ev⟩, ⟨G.D, G.y, G.hy, G.t, G.α, G.β, G.z⟩, rfl⟩

structure MarkedFunctionFieldAction (Γ : Subgroup (padicAbsGaloisGroup p)) (J : Type) where
  M : Type
  [i1 : Field M]
  [i2 : Algebra (RatFunc (Qb p)) M]
  [i3 : FiniteDimensional (RatFunc (Qb p)) M]
  [i4 : Algebra (Qb p) M]
  [i5 : IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  b : J → Place (Qb p) M
  a : Γ →* RingAut M
attribute [instance] MarkedFunctionFieldAction.i1 MarkedFunctionFieldAction.i2 MarkedFunctionFieldAction.i3 MarkedFunctionFieldAction.i4 MarkedFunctionFieldAction.i5

section
variable {p} {Γ : Subgroup (padicAbsGaloisGroup p)} {J : Type}
def MarkedFunctionFieldAction.IsMarkedCurveOfGenus (X : MarkedFunctionFieldAction p Γ J) (g : ℕ) : Prop :=
  FunctionFieldAdelesRiemannRoch.gen (Qb p) X.M = g ∧ Function.Injective X.b ∧
  (∀ σ : Γ, ProPCurveIsomorphisms.Semi p σ (X.a σ : X.M ≃+* X.M) ∧ ∀ (c : J) (z : X.M), z ∈ (X.b c).1 ↔ X.a σ z ∈ (X.b c).1) ∧
  ∀ z : X.M, IsOpen {σ : Γ | X.a σ z = z}
def MarkedFunctionFieldAction.Par (X : MarkedFunctionFieldAction p Γ J) (c : J) (s : X.M) : Prop := IsUnif (X.b c) s ∧ ∀ σ : Γ, X.a σ s = s
def IdentifiesCurve {F E : Type} [Group F] [Group E] (C : Cv p F E J) (X : MarkedFunctionFieldAction p Γ J) (pr : E →* Γ) (ψ : C.M ≃+* X.M) : Prop :=
  ProPCurveIsomorphisms.Semi p 1 ψ ∧ (∀ (e : E) (z : C.M), ψ (C.a e z) = X.a (pr e) (ψ z)) ∧
    ∀ (c : J) (z : C.M), z ∈ (C.b c).1 ↔ ψ z ∈ (X.b c).1
def Coc (θ : Γ → ℤ_[p]) : Prop := Continuous θ ∧ ∀ σ τ : Γ, θ (σ * τ) = θ σ + chG p σ * θ τ
def IsPadicKummerCocycle (ε : ℕ → Qb p) (u : Qb p) (κ : Γ → ℤ_[p]) : Prop := ∃ ρ : ℕ → Qb p, ρ 0 = u ∧
  (∀ m : ℕ, ρ (m + 1) ^ p = ρ m) ∧
  ∀ (σ : Γ) (m : ℕ), (σ : padicAbsGaloisGroup p) (ρ m) = ε m ^ (PadicInt.toZModPow m (κ σ)).val * ρ m
end

structure Dat (Γ : Subgroup (padicAbsGaloisGroup p)) {k n : ℕ} (S : NodalGraphShape k n) where
  X : ∀ v : Fin (S.r + 1), MarkedFunctionFieldAction p Γ (S.Fa v)
  h : Fin (S.r + 1) → ℤ_[p]ˣ
  s : ∀ v : Fin (S.r + 1), S.Fa v → (X v).M
  θ : Fin k → Γ → ℤ_[p]

section
variable {p} {Γ : Subgroup (padicAbsGaloisGroup p)} {k k' n : ℕ} {S : NodalGraphShape k n} {S' : NodalGraphShape k' n}
def Dat.IsFieldNodalDatum (δ : Dat p Γ S) : Prop := (∀ v : Fin (S.r + 1), (δ.X v).IsMarkedCurveOfGenus (S.gv v)) ∧ ∀ e : Fin k,
  (δ.X _).Par (S.ft e) (δ.s _ (S.ft e)) ∧ (δ.X _).Par (S.fo e) (δ.s _ (S.fo e)) ∧ Coc (δ.θ e)
def Dat.Iso (ε : ℕ → Qb p) (δ : Dat p Γ S) (δ' : Dat p Γ S') : Prop :=
  ∃ (σ : Fin (S.r + 1) ≃ Fin (S'.r + 1)) (τ : GraphFlag k n ≃ GraphFlag k' n)
    (ψ : ∀ v : Fin (S.r + 1), (δ.X v).M ≃+* (δ'.X (σ v)).M) (u : GraphFlag k n → Qb p) (κ : GraphFlag k n → Γ → ℤ_[p]),
    (∀ b : GraphFlag k n, S'.vx (τ b) = σ (S.vx b)) ∧ (∀ b : GraphFlag k n, τ (flip b) = flip (τ b)) ∧
    (∀ j : Fin n, τ (Sum.inr j) = Sum.inr j) ∧
    (∀ v : Fin (S.r + 1), ProPCurveIsomorphisms.Semi p 1 (ψ v) ∧ δ'.h (σ v) = δ.h v ∧
      (∀ (γ : Γ) (z : (δ.X v).M), ψ v ((δ.X v).a γ z) = (δ'.X (σ v)).a γ (ψ v z)) ∧
      ∀ (b : S.Fa v) (b' : S'.Fa (σ v)), b'.1 = τ b.1 →
        (∀ z : (δ.X v).M, z ∈ ((δ.X v).b b).1 ↔ ψ v z ∈ ((δ'.X (σ v)).b b').1) ∧
        ((∃ a : Fin k × Bool, b.1 = Sum.inl a) → IsPadicKummerCocycle ε (u b.1) (κ b.1) ∧ ((δ'.X (σ v)).b b').1.valuation
          (ψ v (δ.s v b) / δ'.s (σ v) b' - algebraMap (Qb p) (δ'.X (σ v)).M (u b.1)) < 1)) ∧
    ∀ (e : Fin k) (e' : Fin k') (d : Bool), τ (Sum.inl (e, true)) = Sum.inl (e', d) → ∃ m : ℤ_[p], ∀ γ : Γ,
      δ'.θ e' γ + δ.h (S.vt e) * κ (Sum.inl (e, true)) γ + δ.h (S.vo e) * κ (Sum.inl (e, false)) γ - δ.θ e γ =
        (chG p γ - 1) * m
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {π : E →* Γ}
def Real (A : Grd π.ker S) (C : Cvs A.gr) (ε : ℕ → Qb p) (δ : Dat p Γ S) : Prop :=
  HasCurveVertexStabilisers C ε δ.h ∧ ∃ ψ : ∀ v : Fin (S.r + 1), (C v).M ≃+* (δ.X v).M,
    (∀ v : Fin (S.r + 1), IdentifiesCurve (C v) (δ.X v) (π.comp (VertexStabiliser₂ A.gr v).subtype) (ψ v)) ∧
    ∀ e : Fin k, IsThicknessCharacter C ε δ.h (S.ft e) (S.fo e) (A.t e) ((ψ _).symm (δ.s _ (S.ft e))) ((ψ _).symm (δ.s _ (S.fo e)))
      fun γ : E => δ.θ e (π γ)
end

section
variable {k n : ℕ} {S : NodalGraphShape k n} {D : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (D v)]
  [∀ v : Fin (S.r + 1), TopologicalSpace (D v)] (y : ∀ v : Fin (S.r + 1), S.Fa v → D v)
  {F : Type} [Group F] [TopologicalSpace F]
def Cmp {P : Type} [Group P] (φ : ∀ v : Fin (S.r + 1), D v →* P) (s : Fin k → P) : Prop :=
  ∀ e : Fin k, s e * φ _ (y _ (S.fo e)) * (s e)⁻¹ * φ _ (y _ (S.ft e)) = 1
def Over (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F) {P : Type} [Group P]
    (φ : ∀ v : Fin (S.r + 1), D v →* P) (s : Fin k → P) (ψ : F →* P) (q : Fin (S.r + 1) → P) : Prop :=
  (∀ (v : Fin (S.r + 1)) (d : D v), ψ (i v d) = q v * φ v d * (q v)⁻¹) ∧
  ∀ e : Fin k, ψ (t e) = q (S.vt e) * s e * (q (S.vo e))⁻¹
def IsProPFundamentalGroup (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F) : Prop :=
  (∀ v : Fin (S.r + 1), Continuous (i v)) ∧ Cmp y i t ∧ ∀ (P : Type) [Group P] [Finite P], IsPGroup p P →
    ∀ (φ : ∀ v : Fin (S.r + 1), D v →* P) (s : Fin k → P), (∀ v : Fin (S.r + 1), IsLocallyConstant (φ v)) →
      Cmp y φ s → ∃! a : (F →* P) × (Fin (S.r + 1) → P), IsLocallyConstant a.1 ∧ a.2 0 = 1 ∧ Over i t φ s a.1 a.2
def ProPUniversalProperty (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F) : Prop :=
  ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P], ProP p P →
    ∀ (φ : ∀ v : Fin (S.r + 1), D v →* P) (s : Fin k → P), (∀ v : Fin (S.r + 1), Continuous (φ v)) →
      Cmp y φ s → ∃! a : (F →* P) × (Fin (S.r + 1) → P), Continuous a.1 ∧ a.2 0 = 1 ∧ Over i t φ s a.1 a.2
def ProPVertexGroupsMarked [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v) : Prop :=
  ∀ v : Fin (S.r + 1), ProP p (D v) ∧ MarkSys p (α v) (β v) fun j : Fin (S.nv v) => y v (S.ev v j)
def grd (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v) (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F) :
    Grd F S where
  D v := (i v).range
  y b := i (S.vx b) (y (S.vx b) ⟨b, rfl⟩)
  hy _ := ⟨_, rfl⟩
  t := t
  α v j := (i v).rangeRestrict (α v j)
  β v j := (i v).rangeRestrict (β v j)
  z v j := (i v).rangeRestrict (y v (S.ev v j))
end

section
variable {p} {Γ : Subgroup (padicAbsGaloisGroup p)}
def IsEdgeExtension {E1 E2 : Type} [Group E1] [TopologicalSpace E1] [IsTopologicalGroup E1] [Group E2] [TopologicalSpace E2]
    [IsTopologicalGroup E2] (pr1 : E1 →* Γ) (pr2 : E2 →* Γ) (y1 : pr1.ker) (y2 : pr2.ker)
    (Q : Subgroup (E1 × E2)) : Prop :=
  IsClosed (Q : Set (E1 × E2)) ∧ (∀ η ∈ Q, pr1 η.1 = pr2 η.2) ∧ (∀ σ : Γ, ∃ η ∈ Q, pr1 η.1 = σ) ∧
    ∀ η : E1 × E2, (η ∈ Q ∧ pr1 η.1 = 1) ↔ η ∈ Cyc (((y1 : E1), (y2 : E2)⁻¹) : E1 × E2)
def Glued {k n : ℕ} {S : NodalGraphShape k n} {B : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (B v)]
    [∀ v : Fin (S.r + 1), TopologicalSpace (B v)] (pr : ∀ v : Fin (S.r + 1), B v →* Γ)
    (y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker) (Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e)))
    {E : Type} [Group E] [TopologicalSpace E] (π : E →* Γ) (i : ∀ v : Fin (S.r + 1), (pr v).ker →* π.ker)
    (t : Fin k → π.ker) (J : ∀ v : Fin (S.r + 1), B v →* E) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ ProP p π.ker ∧ IsProPFundamentalGroup p y i t ∧
  (∀ v : Fin (S.r + 1), Continuous (J v) ∧ (∀ γ : B v, π (J v γ) = pr v γ) ∧ ∀ d : (pr v).ker, J v d = i v d) ∧
  ∀ e : Fin k, ∀ η ∈ Q e, (t e : E) * J _ η.2 * (t e : E)⁻¹ = J _ η.1
def IsProPMarkedCurveGroup {B J : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] (pr : B →* Γ) (C : Cv p pr.ker B J)
    (ε : ℕ → Qb p) (y : J → pr.ker) (h : ℤ_[p]ˣ) {g m : ℕ} (α β : Fin g → pr.ker) (ev : Fin m ≃ J) : Prop :=
  C.IsCurveGaloisGroup ε pr.ker.subtype (Γ.subtype.comp pr) y h g ∧ Hyp p pr α β (fun j : Fin m => y (ev j)) ∧
    ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p pr fun j : Fin m => y (ev j)
end

end
end AbsoluteGrothendieck.NodalDataConverse
