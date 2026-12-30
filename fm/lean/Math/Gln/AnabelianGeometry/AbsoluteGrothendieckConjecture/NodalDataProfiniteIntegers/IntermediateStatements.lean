import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.StabiliserStatements

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt Edge GraphFieldBijection MkIso CarriesVertexGroupInducing)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA MkAll cu)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups MarkedSurfaceExtensionHypotheses Nod Can WeightAndNoNodeAtSmallLevels)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd MarkedFunctionFieldAction IdentifiesCurve Cmp Over grd IsEdgeExtension)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n k' n' : ℕ}
def ProfinitePresentationProperty (G : CuspidalGraphOfGroups F k n) : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P]
    (φ : ∀ v : Fin (G.r + 1), G.D v →* P) (s : Fin k → P), (∀ v : Fin (G.r + 1), Continuous (φ v)) →
    G.Cmp φ s → ∃! a : (F →* P) × (Fin (G.r + 1) → P), Continuous a.1 ∧ a.2 0 = 1 ∧ G.Over φ s a.1 a.2
def Cov (G : CuspidalGraphOfGroups F k n) (N : Subgroup F) (S : NodalGraphShape k' n') (A : Grd N S) (pv : Fin (S.r + 1) → Fin (G.r + 1))
    (fv : Fin (S.r + 1) → F) (pb : GraphFlag k' n' → GraphFlag k n) (fb : GraphFlag k' n' → F) : Prop :=
  (∀ (w : Fin (S.r + 1)) (d : N), d ∈ A.D w ↔ (fv w)⁻¹ * d * fv w ∈ G.D (pv w)) ∧
  (∀ (v : Fin (G.r + 1)) (f : F), ∃! w : Fin (S.r + 1), pv w = v ∧ ∃ u ∈ N, ∃ d ∈ G.D v, f = u * fv w * d) ∧
  (∀ b : GraphFlag k' n', G.vx (pb b) = pv (S.vx b) ∧ (fv (S.vx b))⁻¹ * fb b ∈ G.D (pv (S.vx b)) ∧
    (A.y b : F) = cu N (fb b) (G.y (pb b))) ∧
  (∀ (b : GraphFlag k n) (f : F), ∃! b' : GraphFlag k' n', pb b' = b ∧ ∃ u ∈ N, ∃ z ∈ Cyc (G.y b), f = u * fb b' * z) ∧
  (∀ e' : Fin k', ∃ e : Fin k, pb (Sum.inl (e', true)) = Sum.inl (e, true) ∧ pb (Sum.inl (e', false)) = Sum.inl (e, false) ∧
    (A.t e' : F) * fb (Sum.inl (e', false)) = fb (Sum.inl (e', true)) * G.t e) ∧
  ∀ j' : Fin n', ∃ j : Fin n, pb (Sum.inr j') = Sum.inr j
end

section
variable {k n : ℕ} {S : NodalGraphShape k n} {D : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (D v)]
  [∀ v : Fin (S.r + 1), TopologicalSpace (D v)] (y : ∀ v : Fin (S.r + 1), S.Fa v → D v)
  {F : Type} [Group F] [TopologicalSpace F]
def IsProfiniteFundamentalGroup (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F) : Prop :=
  (∀ v : Fin (S.r + 1), Continuous (i v)) ∧ Cmp y i t ∧ ∀ (P : Type) [Group P] [Finite P],
    ∀ (φ : ∀ v : Fin (S.r + 1), D v →* P) (s : Fin k → P), (∀ v : Fin (S.r + 1), IsLocallyConstant (φ v)) →
      Cmp y φ s → ∃! a : (F →* P) × (Fin (S.r + 1) → P), IsLocallyConstant a.1 ∧ a.2 0 = 1 ∧ Over i t φ s a.1 a.2
def ProfiniteUniversalProperty (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F) : Prop :=
  ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P],
    ∀ (φ : ∀ v : Fin (S.r + 1), D v →* P) (s : Fin k → P), (∀ v : Fin (S.r + 1), Continuous (φ v)) →
      Cmp y φ s → ∃! a : (F →* P) × (Fin (S.r + 1) → P), Continuous a.1 ∧ a.2 0 = 1 ∧ Over i t φ s a.1 a.2
def ProfiniteVertexGroupsMarked [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v) : Prop :=
  ∀ v : Fin (S.r + 1), PreAll (α v) (β v) fun j : Fin (S.nv v) => y v (S.ev v j)
end

variable (p : ℕ) [Fact p.Prime]
section
variable {p} {Γ : Subgroup (padicAbsGaloisGroup p)}
def Glued {k n : ℕ} {S : NodalGraphShape k n} {B : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (B v)]
    [∀ v : Fin (S.r + 1), TopologicalSpace (B v)] (pr : ∀ v : Fin (S.r + 1), B v →* Γ)
    (y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker) (Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e)))
    {E : Type} [Group E] [TopologicalSpace E] (π : E →* Γ) (i : ∀ v : Fin (S.r + 1), (pr v).ker →* π.ker)
    (t : Fin k → π.ker) (J : ∀ v : Fin (S.r + 1), B v →* E) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ IsProfiniteFundamentalGroup y i t ∧
  (∀ v : Fin (S.r + 1), Continuous (J v) ∧ (∀ γ : B v, π (J v γ) = pr v γ) ∧ ∀ d : (pr v).ker, J v d = i v d) ∧
  ∀ e : Fin k, ∀ η ∈ Q e, (t e : E) * J _ η.2 * (t e : E)⁻¹ = J _ η.1
def IsProfiniteMarkedCurveGroup {B J : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] (pr : B →* Γ) (C : Cv p pr.ker B J)
    (ε : ℕ+ → Qb p) (y : J → pr.ker) (h : ProfiniteInt₂ˣ) {g m : ℕ} (α β : Fin g → pr.ker) (ev : Fin m ≃ J) : Prop :=
  IsMaximalUnramifiedTower C ε pr.ker.subtype (Γ.subtype.comp pr) y h g ∧ IsAffineMarkedExtension p pr α β fun j : Fin m => y (ev j)
end

def H0_Cut : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (m : ProfiniteInt₂), IsOpen (Γ : Set (padicAbsGaloisGroup p)) →
    (∀ σ ∈ Γ, (chA p σ - 1) * m = 0) → m = 0
def Cusp_Cut : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (z : Fin n → F),
    PreAll α β z → 3 ≤ 2 * g + n → (∀ c : Fin n, ProfinitePowInjective (z c)) ∧
    ∀ (c c' : Fin n) (d : F) (m : ℕ), 0 < m → d⁻¹ * z c ^ m * d ∈ Cyc (z c') → c' = c ∧ d ∈ Cyc (z c)
def Con_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k n : ℕ) (S : NodalGraphShape k n) (A : Grd F S) (x : Fin n → F),
    1 ≤ n → HasHyperbolicVertexGroups A.gr x → PresAll A.gr → S.IsStableConnectedWithLeg ∧ ∀ v : Fin (S.r + 1), 1 ≤ S.nv v
def Lim_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k n : ℕ) (G : CuspidalGraphOfGroups F k n), PresAll G → ProfinitePresentationProperty G
def Cov_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k n : ℕ) (G : CuspidalGraphOfGroups F k n) (x : Fin n → F) (N : Subgroup F),
    HasHyperbolicVertexGroups G x → PresAll G → (∀ v : Fin (G.r + 1), 1 ≤ G.nv v) → IsOpen (N : Set F) → N.Normal →
    ∃ (k' n' : ℕ) (S : NodalGraphShape k' n') (A : Grd N S) (pv : Fin (S.r + 1) → Fin (G.r + 1)) (fv : Fin (S.r + 1) → F)
      (pb : GraphFlag k' n' → GraphFlag k n) (fb : GraphFlag k' n' → F), Cov G N S A pv fv pb fb ∧
      HasHyperbolicVertexGroups A.gr (fun j : Fin n' => A.y (Sum.inr j)) ∧ PresAll A.gr
def Cpl_Cut : Prop := Con_Cut → p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (N : Subgroup F) (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1]
    (q : N →* F1) (k n : ℕ) (S : NodalGraphShape k n) (A : Grd N S) (x : Fin n → N), IsOpen (N : Set F) → ProfiniteSurfaceGroupLocal.Up p N q → 1 ≤ n →
    HasHyperbolicVertexGroups A.gr x → PresAll A.gr →
    ∃ (g1 : ℕ) (α1 β1 : Fin g1 → F1) (x1 : Fin n → F1) (A1 : Grd F1 S) (d : GraphFlag k n → N), ProP p F1 ∧
      MarkSys p α1 β1 x1 ∧ A1.gr.Good p x1 g1 ∧ A1.gr.Rig ∧
      (∀ w : Fin (S.r + 1), A1.D w = (A.D w).map q ∧ (∀ j : Fin (S.nv w), (A1.z w j : F1) = A1.y (S.ev w j).1) ∧
        ∀ u ∈ A.D w, q u = 1 ↔ CurveGroupIsomorphisms.InO p (A.D w) u) ∧
      (∀ b : GraphFlag k n, d b ∈ A.D (S.vx b) ∧ A1.y b = q (d b * A.y b * (d b)⁻¹)) ∧
      ∀ e : Fin k, A1.t e = q (d (Sum.inl (e, true)) * A.t e * (d (Sum.inl (e, false)))⁻¹)
def Rig_Cut : Prop := Cusp_Cut p → Con_Cut → Cov_Cut → Cpl_Cut p → p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (k n : ℕ) (G : CuspidalGraphOfGroups F k n) (x : Fin n → F), 1 ≤ n → HasHyperbolicVertexGroups G x → PresAll G →
    IsRigidProfiniteGraph G ∧ G.Conn p ∧ ∀ v : Fin (G.r + 1), 1 ≤ G.nv v

def Stab_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n),
    IsAffineMarkedExtension p π α β x → Nod p π x g G → IsRigidProfiniteGraph G ∧ (∀ v : Fin (G.r + 1), 1 ≤ G.nv v) ∧
    (∀ e : E, ∃ I : CuspidalGraphOfGroups.Iso G G, Legs I ∧ PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e) (chF π e) I ∧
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
def ExtensionIsoFromTowers : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (J : Type) (C : Cv p F E J)
    (ι : F →* E) (pr : E →* padicAbsGaloisGroup p) (y : J → F) (h : ProfiniteInt₂ˣ) (g : ℕ)
    (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F'] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (J' : Type) (C' : Cv p F' E' J')
    (ι' : F' →* E') (pr' : E' →* padicAbsGaloisGroup p) (y' : J' → F') (h' : ProfiniteInt₂ˣ) (g' : ℕ) (ε : ℕ+ → Qb p)
    (σ : padicAbsGaloisGroup p) (Θ : E ≃* E') (φ : F ≃* F') (τ : J ≃ J') (u : ProfiniteInt₂), IsCompatiblePrimitiveRootSystem₃ ε →
    IsMaximalUnramifiedTower C ε ι pr y h g → IsAffineHyperbolicExtension ι pr y g → IsMaximalUnramifiedTower C' ε ι' pr' y' h' g' → IsAffineHyperbolicExtension ι' pr' y' g' → Continuous Θ →
    (∀ d : F, Θ (ι d) = ι' (φ d)) → (∀ e : E, pr' (Θ e) = σ * pr e * σ⁻¹) →
    (∀ c : J, ∃ f : F', PwA (y' (τ c)) u (f⁻¹ * φ (y c) * f)) →
    (h : ProfiniteInt₂) * u = h' * chA p σ ∧ ∃ (ψ : C.M ≃+* C'.M) (T : Fx C.π ≃+* Fx C'.π), ProPCurveIsomorphisms.Semi p σ ψ ∧
      C.OverT C' ψ T ∧ (∀ e : E, C.ConjugatesAction C' T e (Θ e)) ∧
      (∀ (c : J) (z : C.M), z ∈ (C.b c).1 ↔ ψ z ∈ (C'.b (τ c)).1) ∧
      ∀ T1 : Fx C.π ≃+* Fx C'.π, C.SemiT C' σ T1 → (∀ d : F, C.ConjugatesAction C' T1 (ι d) (ι' (φ d))) → T1 = T
def CurveIsoLiftsToExtensions : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (J : Type) (C : Cv p F E J)
    (ι : F →* E) (pr : E →* padicAbsGaloisGroup p) (y : J → F) (h : ProfiniteInt₂ˣ) (g : ℕ)
    (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F'] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (J' : Type) (C' : Cv p F' E' J')
    (ι' : F' →* E') (pr' : E' →* padicAbsGaloisGroup p) (y' : J' → F') (g' : ℕ) (ε : ℕ+ → Qb p)
    (ψ : C.M ≃+* C'.M) (τ : J ≃ J'), IsCompatiblePrimitiveRootSystem₃ ε →
    IsMaximalUnramifiedTower C ε ι pr y h g → IsAffineHyperbolicExtension ι pr y g → IsMaximalUnramifiedTower C' ε ι' pr' y' h g' → IsAffineHyperbolicExtension ι' pr' y' g' → pr.range = pr'.range →
    ProPCurveIsomorphisms.Semi p 1 ψ → (∀ (e : E) (e' : E'), pr e = pr' e' → ∀ z : C.M, ψ (C.a e z) = C'.a e' (ψ z)) →
    (∀ (c : J) (z : C.M), z ∈ (C.b c).1 ↔ ψ z ∈ (C'.b (τ c)).1) →
    ∃ (T : Fx C.π ≃+* Fx C'.π) (Θ : E ≃* E') (φ : F ≃* F'), C.OverT C' ψ T ∧ Continuous Θ ∧ Continuous φ ∧
      (∀ e : E, C.ConjugatesAction C' T e (Θ e)) ∧ (∀ d : F, Θ (ι d) = ι' (φ d)) ∧ (∀ e : E, pr' (Θ e) = pr e) ∧
      ∀ c : J, IsConj (φ (y c)) (y' (τ c))
def Crv_Cut : Prop := Stab_Cut p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (ε : ℕ+ → Qb p),
    IsAffineMarkedExtension p π α β x → Nod p π x g G → IsCompatiblePrimitiveRootSystem₃ ε →
    ∃ (C : Cvs G) (h : Fin (G.r + 1) → ProfiniteInt₂ˣ), IsCurveStabilizerProfinite C ε h
def Inj_Cut : Prop := Stab_Cut p → Lim_Cut → H0_Cut p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (Θ : E ≃* E),
    MarkedSurfaceExtensionHypotheses p π α β x → Nod p π x g G → Continuous Θ → (∀ e : E, π (Θ e) = π e) →
    (∀ v : Fin (G.r + 1), ∃ f : π.ker, ∀ γ ∈ VertexStabiliser₂ G v, Θ γ = f * γ * (f : E)⁻¹) →
    ∃ f : π.ker, ∀ e : E, Θ e = f * e * (f : E)⁻¹
def Ext_Cut : Prop := Stab_Cut p → Lim_Cut → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker)
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (G' : CuspidalGraphOfGroups π'.ker k' n)
    (I : CuspidalGraphOfGroups.Iso G G') (Θ : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' (I.σ v))
    (φ : ∀ v : Fin (G.r + 1), G.D v ≃* G'.D (I.σ v)) (s : Fin k → π'.ker),
    MarkedSurfaceExtensionHypotheses p π α β x → MarkedSurfaceExtensionHypotheses p π' α' β' x' → Nod p π x g G → Nod p π' x' g' G' →
    E1 G = ⊤ → E1 G' = ⊤ → Legs I → (∀ v : Fin (G.r + 1), Continuous (Θ v) ∧ Continuous (φ v) ∧
      (∀ γ : VertexStabiliser₂ G v, π' (Θ v γ) = π γ) ∧ (∀ d : G.D v, Θ v (inc G v d) = inc G' (I.σ v) (φ v d)) ∧
      ∀ (b : FlagAtVertex G v) (b' : FlagAtVertex G' (I.σ v)), b'.1 = I.τ b.1 → IsConj (φ v (yAt G v b)) (yAt G' (I.σ v) b')) →
    (∀ (e : Fin k) (γ : VertexStabiliser₂ G (G.vt e)) (η : VertexStabiliser₂ G (G.vo e)), (γ : E) ∈ St G (Sum.inl (e, true)) →
      (η : E) = (G.t e : E)⁻¹ * γ * G.t e → (Θ _ γ : E') = s e * Θ _ η * (s e : E')⁻¹) →
    ∃ (Ψ : E ≃* E') (q : Fin (G.r + 1) → π'.ker), MkIso π π' x x' Ψ ∧
      ∀ (v : Fin (G.r + 1)) (γ : VertexStabiliser₂ G v), Ψ γ = q v * Θ v γ * (q v : E')⁻¹
def StabilizerIsosGlue : Prop := Stab_Cut p → Lim_Cut → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker)
    (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (π' : E' →* Γ) (g' : ℕ)
    (α' β' : Fin g' → π'.ker) (x' : Fin n → π'.ker) (k k' : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (G' : CuspidalGraphOfGroups π'.ker k' n)
    (I : CuspidalGraphOfGroups.Iso G G') (Θ : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' (I.σ v))
    (φ : ∀ v : Fin (G.r + 1), G.D v ≃* G'.D (I.σ v)) (s : Fin k → π'.ker),
    MarkedSurfaceExtensionHypotheses p π α β x → MarkedSurfaceExtensionHypotheses p π' α' β' x' → Nod p π x g G → Nod p π' x' g' G' →
    Legs I → (∀ v : Fin (G.r + 1), Continuous (Θ v) ∧ Continuous (φ v) ∧
      (∀ γ : VertexStabiliser₂ G v, π' (Θ v γ) = π γ) ∧ (∀ d : G.D v, Θ v (inc G v d) = inc G' (I.σ v) (φ v d)) ∧
      ∀ (b : FlagAtVertex G v) (b' : FlagAtVertex G' (I.σ v)), b'.1 = I.τ b.1 → IsConj (φ v (yAt G v b)) (yAt G' (I.σ v) b')) →
    (∀ (e : Fin k) (γ : VertexStabiliser₂ G (G.vt e)) (η : VertexStabiliser₂ G (G.vo e)), (γ : E) ∈ St G (Sum.inl (e, true)) →
      (η : E) = (G.t e : E)⁻¹ * γ * G.t e → (Θ _ γ : E') = s e * Θ _ η * (s e : E')⁻¹) →
    ∃ (Ψ : E1 G ≃* E1 G') (q : Fin (G.r + 1) → π'.ker), Continuous Ψ ∧ (∀ e : E1 G, π' (Ψ e) = π e) ∧
      (∀ (j : Fin n) (e : E1 G), (e : E) = x j → ∃ f : π'.ker, (Ψ e : E') = f * x' j * (f : E')⁻¹) ∧
      ∀ (v : Fin (G.r + 1)) (γ : VertexStabiliser₂ G v) (e : E1 G), (e : E) = γ → (Ψ e : E') = q v * Θ v γ * (q v : E')⁻¹

def ProfiniteFundamentalGroupExists : Prop := ∀ (k n : ℕ) (S : NodalGraphShape k n) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v), S.IsStableConnectedWithLeg →
    ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
      (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), IsProfiniteFundamentalGroup y i t
def FundamentalGroupProfiniteUniversal : Prop := ∀ (k n : ℕ) (S : NodalGraphShape k n) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), IsProfiniteFundamentalGroup y i t → ProfiniteUniversalProperty y i t
def Type_Cut : Prop := ∀ (k n : ℕ) (S : NodalGraphShape k n) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), S.IsStableConnectedWithLeg → ProfiniteVertexGroupsMarked y α β → IsProfiniteFundamentalGroup y i t →
    ∃ (g : ℕ) (α' β' : Fin g → F) (x : Fin n → F), PreAll α' β' x ∧
      (∑ v : Fin (S.r + 1), S.gv v) + k = g + S.r ∧ ∀ j : Fin n, IsConj (i _ (y _ (S.fl j))) (x j)
def VertexGroupsInject : Prop := ∀ (k n : ℕ) (S : NodalGraphShape k n) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), S.IsStableConnectedWithLeg → ProfiniteVertexGroupsMarked y α β → IsProfiniteFundamentalGroup y i t →
    ∀ v : Fin (S.r + 1), Function.Injective (i v)
def ImageGraphOfGroups : Prop := ∀ (k n : ℕ) (S : NodalGraphShape k n) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F) (x : Fin n → F), S.IsStableConnectedWithLeg → ProfiniteVertexGroupsMarked y α β → IsProfiniteFundamentalGroup y i t →
    (∀ v : Fin (S.r + 1), Function.Injective (i v)) → (∀ j : Fin n, IsConj (i _ (y _ (S.fl j))) (x j)) →
    HasHyperbolicVertexGroups (grd y α β i t).gr x ∧ PresAll (grd y α β i t).gr
def AmalgamationOfVertexExtensions : Prop := FundamentalGroupProfiniteUniversal → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (k n : ℕ) (S : NodalGraphShape k n) (B : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (B v)] [∀ v : Fin (S.r + 1), TopologicalSpace (B v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (B v)] [∀ v : Fin (S.r + 1), CompactSpace (B v)]
    [∀ v : Fin (S.r + 1), T2Space (B v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (B v)]
    (pr : ∀ v : Fin (S.r + 1), B v →* Γ) (y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker)
    (Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e)))
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (i : ∀ v : Fin (S.r + 1), (pr v).ker →* F) (t : Fin k → F),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → (∀ v : Fin (S.r + 1), Continuous (pr v) ∧ Function.Surjective (pr v)) →
    (∀ e : Fin k, IsEdgeExtension (pr _) (pr _) (y _ (S.ft e)) (y _ (S.fo e)) (Q e)) → IsProfiniteFundamentalGroup y i t →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (i' : ∀ v : Fin (S.r + 1), (pr v).ker →* π.ker) (t' : Fin k → π.ker)
      (J : ∀ v : Fin (S.r + 1), B v →* E), Glued pr y Q π i' t' J
def Loc_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (J : Type) (X : MarkedFunctionFieldAction p Γ J) (g m : ℕ) (ev : Fin m ≃ J)
    (h : ProfiniteInt₂ˣ) (ε : ℕ+ → Qb p), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → X.IsMarkedCurveOfGenus g → 1 ≤ m → 3 ≤ 2 * g + m → IsCompatiblePrimitiveRootSystem₃ ε →
    ∃ (B : Type) (_ : Group B) (_ : TopologicalSpace B) (_ : IsTopologicalGroup B) (_ : CompactSpace B)
      (_ : T2Space B) (_ : TotallyDisconnectedSpace B) (pr : B →* Γ) (C : Cv p pr.ker B J) (y : J → pr.ker) (α β : Fin g → pr.ker)
      (ψ : C.M ≃+* X.M), IsProfiniteMarkedCurveGroup pr C ε y h α β ev ∧ IdentifiesCurve C X pr ψ
def Edge_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (ε : ℕ+ → Qb p) (θ : Γ → ProfiniteInt₂)
    (B1 : Type) [Group B1] [TopologicalSpace B1] [IsTopologicalGroup B1] [CompactSpace B1] [T2Space B1]
    [TotallyDisconnectedSpace B1] (J1 : Type) (pr1 : B1 →* Γ) (C1 : Cv p pr1.ker B1 J1) (y1 : J1 → pr1.ker) (h1 : ProfiniteInt₂ˣ) (g1 m1 : ℕ)
    (α1 β1 : Fin g1 → pr1.ker) (ev1 : Fin m1 ≃ J1) (c1 : J1) (s1 : C1.M)
    (B2 : Type) [Group B2] [TopologicalSpace B2] [IsTopologicalGroup B2] [CompactSpace B2] [T2Space B2]
    [TotallyDisconnectedSpace B2] (J2 : Type) (pr2 : B2 →* Γ) (C2 : Cv p pr2.ker B2 J2) (y2 : J2 → pr2.ker) (h2 : ProfiniteInt₂ˣ) (g2 m2 : ℕ)
    (α2 β2 : Fin g2 → pr2.ker) (ev2 : Fin m2 ≃ J2) (c2 : J2) (s2 : C2.M), IsCompatiblePrimitiveRootSystem₃ ε → IsCyclotomicCocycleProfinite θ →
    IsProfiniteMarkedCurveGroup pr1 C1 ε y1 h1 α1 β1 ev1 → IsProfiniteMarkedCurveGroup pr2 C2 ε y2 h2 α2 β2 ev2 → C1.Par c1 s1 → C2.Par c2 s2 →
    ∃ (O1 : ValuationSubring (Fx C1.π)) (O2 : ValuationSubring (Fx C2.π)) (κ1 : B1 → ProfiniteInt₂) (κ2 : B2 → ProfiniteInt₂)
      (Q : Subgroup (B1 × B2)), C1.IsPlaceWithCyclicStabiliser pr1.ker.subtype c1 (y1 c1) O1 ∧ C2.IsPlaceWithCyclicStabiliser pr2.ker.subtype c2 (y2 c2) O2 ∧
      IsKummerCocycleAt C1 ε O1 s1 κ1 ∧ IsKummerCocycleAt C2 ε O2 s2 κ2 ∧ IsEdgeExtension pr1 pr2 (y1 c1) (y2 c2) Q ∧
      ∀ η ∈ Q, θ (pr1 η.1) = h1 * κ1 η.1 + h2 * κ2 η.2
def Fix_Cut : Prop := Rig_Cut p → ImageGraphOfGroups → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (k n : ℕ) (S : NodalGraphShape k n) (B : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (B v)] [∀ v : Fin (S.r + 1), TopologicalSpace (B v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (B v)] [∀ v : Fin (S.r + 1), CompactSpace (B v)]
    [∀ v : Fin (S.r + 1), T2Space (B v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (B v)]
    (pr : ∀ v : Fin (S.r + 1), B v →* Γ) (y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker)
    (Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e)))
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (i : ∀ v : Fin (S.r + 1), (pr v).ker →* π.ker) (t : Fin k → π.ker)
    (J : ∀ v : Fin (S.r + 1), B v →* E) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → (pr v).ker) (g : ℕ)
    (α' β' : Fin g → π.ker) (x : Fin n → π.ker) (ε : ℕ+ → Qb p) (h : Fin (S.r + 1) → ProfiniteInt₂ˣ)
    (C : ∀ v : Fin (S.r + 1), Cv p (pr v).ker (B v) (S.Fa v)), S.IsStableConnectedWithLeg → IsCompatiblePrimitiveRootSystem₃ ε →
    (∀ v : Fin (S.r + 1), IsProfiniteMarkedCurveGroup (pr v) (C v) ε (y v) (h v) (α v) (β v) (S.ev v)) → Glued pr y Q π i t J →
    (∀ v : Fin (S.r + 1), Function.Injective (i v)) → PreAll α' β' x →
    (∑ v : Fin (S.r + 1), S.gv v) + k = g + S.r → (∀ j : Fin n, IsConj (i _ (y _ (S.fl j))) (x j)) →
    IsAffineMarkedExtension p π α' β' x ∧ Nod p π x g (grd y α β i t).gr ∧ E1 (grd y α β i t).gr = ⊤ ∧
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
    Glued pr y Q π i t J → (∀ v : Fin (S.r + 1), Function.Injective (i v)) → IsAffineMarkedExtension p π α' β' x →
    Nod p π x g (grd y α β i t).gr →
    (∀ v : Fin (S.r + 1), Function.Injective (J v) ∧ (J v).range = VertexStabiliser₂ (grd y α β i t).gr v) →
    ∃ C' : Cvs (grd y α β i t).gr, Real (grd y α β i t) C' ε δ

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
