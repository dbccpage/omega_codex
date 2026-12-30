import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Statement

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Flow_Cut : Prop := ∀ (k n : ℕ) (S : NodalGraphShape k n) (A : Type) [AddCommGroup A] (a : Fin (S.r + 1) → A) (c : Fin k → A)
    (l : Fin n → A), S.IsStableConnectedWithLeg → ∑ v : Fin (S.r + 1), a v = ∑ e : Fin k, c e + ∑ j : Fin n, l j →
    ∃ lam : GraphFlag k n → A, (∀ v : Fin (S.r + 1), ∑ j : Fin (S.nv v), lam (S.ev v j).1 = a v) ∧
      (∀ e : Fin k, lam (Sum.inl (e, false)) + lam (Sum.inl (e, true)) = c e) ∧ ∀ j : Fin n, lam (Sum.inr j) = l j
def GraphFundamentalGroupExists : Prop := ∀ (k n : ℕ) (S : NodalGraphShape k n) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v), S.IsStableConnectedWithLeg →
    ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
      (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), ProP p F ∧ IsProPFundamentalGroup p y i t
def Lim_Cut : Prop := ∀ (k n : ℕ) (S : NodalGraphShape k n) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), IsProPFundamentalGroup p y i t → ProPUniversalProperty p y i t
def CupProductNondegenerateOnGraph : Prop := Flow_Cut → ∀ (k n : ℕ) (S : NodalGraphShape k n) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), S.IsStableConnectedWithLeg → ProPVertexGroupsMarked p y α β → ProP p F → IsProPFundamentalGroup p y i t →
    ∀ c0 : Fin n, CurveSurfaceGroup.CupProductNondegenerateAt p (fun j : Fin n => i _ (y _ (S.fl j))) c0
def Type_Cut : Prop := Flow_Cut → CupProductNondegenerateOnGraph p → ∀ (k n : ℕ) (S : NodalGraphShape k n) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), S.IsStableConnectedWithLeg → ProPVertexGroupsMarked p y α β → ProP p F → IsProPFundamentalGroup p y i t →
    ∃ (g : ℕ) (α' β' : Fin g → F) (x : Fin n → F), MarkSys p α' β' x ∧
      (∑ v : Fin (S.r + 1), S.gv v) + k = g + S.r ∧ ∀ j : Fin n, IsConj (i _ (y _ (S.fl j))) (x j)
def Inj_Cut : Prop := Flow_Cut → ∀ (k n : ℕ) (S : NodalGraphShape k n) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), S.IsStableConnectedWithLeg → ProPVertexGroupsMarked p y α β → ProP p F → IsProPFundamentalGroup p y i t → IsFreeProP p (⊤ : Subgroup F) →
    ∀ v : Fin (S.r + 1), Function.Injective (i v)
def Cls_Cut : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (k : ℕ) (G : CuspidalGraphOfGroups F k n),
    ProP p F → MarkSys p α β x → G.Str p x → G.Conn p → G.Pres p → G.Cls x
def ImageGraphProperty : Prop := ∀ (k n : ℕ) (S : NodalGraphShape k n) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F) (g : ℕ) (x : Fin n → F), S.IsStableConnectedWithLeg → ProPVertexGroupsMarked p y α β → ProP p F → IsProPFundamentalGroup p y i t →
    (∀ v : Fin (S.r + 1), Function.Injective (i v)) → (∀ j : Fin n, IsConj (i _ (y _ (S.fl j))) (x j)) →
    (grd y α β i t).gr.Str p x ∧ (grd y α β i t).gr.Conn p ∧ (grd y α β i t).gr.Pres p ∧ (grd y α β i t).gr.IsMarkedGraph p x
def AmalgamationOfVertexExtensions : Prop := Lim_Cut p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (k n : ℕ) (S : NodalGraphShape k n) (B : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (B v)] [∀ v : Fin (S.r + 1), TopologicalSpace (B v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (B v)] [∀ v : Fin (S.r + 1), CompactSpace (B v)]
    [∀ v : Fin (S.r + 1), T2Space (B v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (B v)]
    (pr : ∀ v : Fin (S.r + 1), B v →* Γ) (y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker)
    (Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e)))
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (i : ∀ v : Fin (S.r + 1), (pr v).ker →* F) (t : Fin k → F),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → (∀ v : Fin (S.r + 1), Continuous (pr v) ∧ Function.Surjective (pr v)) →
    (∀ e : Fin k, IsEdgeExtension (pr _) (pr _) (y _ (S.ft e)) (y _ (S.fo e)) (Q e)) → ProP p F → IsProPFundamentalGroup p y i t →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (i' : ∀ v : Fin (S.r + 1), (pr v).ker →* π.ker) (t' : Fin k → π.ker)
      (J : ∀ v : Fin (S.r + 1), B v →* E), Glued pr y Q π i' t' J
def HT_Cut : Prop := p ≠ 2 → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ)
    (α β : Fin g → F) (x : Fin n → F) (m : ℕ) (A : Fin m → Subgroup F) (f : Fin m → H0 → F),
    IsOpen (H0 : Set (padicInertiaSubgroup p)) → ProP p F → isJointlyContinuousAction p H0 F ρ → MarkSys p α β x → Marked p ρ x →
    (∀ (a : Fin m) (σ τ : H0), f a (σ * τ) = f a σ * ρ σ (f a τ)) →
    (∀ (a : Fin m) (σ : H0), ∀ d ∈ A a, f a σ * ρ σ d * (f a σ)⁻¹ ∈ A a) →
    (∀ (a : Fin m) (φ : A a → ℂ_[p]), isContinuousHomToCp p (A a) φ → φ ∈ Submodule.span ℂ_[p]
      {ψ : A a → ℂ_[p] | isContinuousHomToCp p (A a) ψ ∧ ∃ w : ℤ, (w = 0 ∨ w = 1) ∧ ∀ (σ : H0) (d d' : A a),
        (d' : F) = f a σ * ρ σ d * (f a σ)⁻¹ →
          ψ d' = chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ^ w * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • ψ d}) →
    (∀ l : F → ℤ_[p], IsHom p ⊤ l → (∀ a : Fin m, ∀ d ∈ A a, l d = 0) → ∀ (σ : H0) (z : F), l (ρ σ z) = l z) →
    (∀ c : Fin n, ∃ (a : Fin m) (s : F), s * x c * s⁻¹ ∈ A a) →
    ∀ φ : (⊤ : Subgroup F) → ℂ_[p], isContinuousHomToCp p ⊤ φ → φ ∈ Submodule.span ℂ_[p]
      {ψ : (⊤ : Subgroup F) → ℂ_[p] | ∃ w : ℤ, (w = 0 ∨ w = 1) ∧ isCyclotomicEigenHom p ρ ⊤ H0 w ψ}
def GluedExtensionWeightCondition : Prop := HT_Cut p → Lim_Cut p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (k n : ℕ) (S : NodalGraphShape k n) (B : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (B v)] [∀ v : Fin (S.r + 1), TopologicalSpace (B v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (B v)] [∀ v : Fin (S.r + 1), CompactSpace (B v)]
    [∀ v : Fin (S.r + 1), T2Space (B v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (B v)]
    (pr : ∀ v : Fin (S.r + 1), B v →* Γ) (y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker)
    (Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e)))
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (i : ∀ v : Fin (S.r + 1), (pr v).ker →* π.ker) (t : Fin k → π.ker)
    (J : ∀ v : Fin (S.r + 1), B v →* E) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → (pr v).ker) (g : ℕ)
    (α' β' : Fin g → π.ker) (x : Fin n → π.ker),
    (∀ v : Fin (S.r + 1), Hyp p (pr v) (α v) (β v) fun j : Fin (S.nv v) => y v (S.ev v j)) →
    (∀ e : Fin k, IsEdgeExtension (pr _) (pr _) (y _ (S.ft e)) (y _ (S.fo e)) (Q e)) → Glued pr y Q π i t J →
    (∀ v : Fin (S.r + 1), Function.Injective (i v)) → MarkSys p α' β' x →
    (∀ j : Fin n, IsConj (i _ (y _ (S.fl j))) (x j)) → Hyp p π α' β' x
def NSv {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* Γ)
    (D : Subgroup π.ker) {m : ℕ} (z : Fin m → D) : Prop :=
  ∀ c : D, MaxCyc c → c ∉ Cusp z → ¬ ∃ T : Finset D, ∀ γ ∈ ExtensionNormaliser π D, ∀ c' : D,
    ((c' : π.ker) : E) = γ * (c : π.ker) * γ⁻¹ → ∃ w ∈ T, ConjCyc w c'
def Nod_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n), Hyp p π α β x → G.Good p x g →
    E1 G = ⊤ → (∀ v : Fin (G.r + 1), NSv p π (G.D v) (G.z v)) → Nodes π x G.c
def Loc_Cut : Prop := ReMarking p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (J : Type) (X : MarkedFunctionFieldAction p Γ J) (g m : ℕ) (ev : Fin m ≃ J)
    (h : ℤ_[p]ˣ) (ε : ℕ → Qb p), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → X.IsMarkedCurveOfGenus g → 1 ≤ m → 3 ≤ 2 * g + m → CurveSurfaceGroup.Eps p ε →
    ∃ (B : Type) (_ : Group B) (_ : TopologicalSpace B) (_ : IsTopologicalGroup B) (_ : CompactSpace B)
      (_ : T2Space B) (_ : TotallyDisconnectedSpace B) (pr : B →* Γ) (C : Cv p pr.ker B J) (y : J → pr.ker) (α β : Fin g → pr.ker)
      (ψ : C.M ≃+* X.M), IsProPMarkedCurveGroup pr C ε y h α β ev ∧ IdentifiesCurve C X pr ψ
def Edge_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (ε : ℕ → Qb p) (θ : Γ → ℤ_[p])
    (B1 : Type) [Group B1] [TopologicalSpace B1] [IsTopologicalGroup B1] [CompactSpace B1] [T2Space B1]
    [TotallyDisconnectedSpace B1] (J1 : Type) (pr1 : B1 →* Γ) (C1 : Cv p pr1.ker B1 J1) (y1 : J1 → pr1.ker) (h1 : ℤ_[p]ˣ) (g1 m1 : ℕ)
    (α1 β1 : Fin g1 → pr1.ker) (ev1 : Fin m1 ≃ J1) (c1 : J1) (s1 : C1.M)
    (B2 : Type) [Group B2] [TopologicalSpace B2] [IsTopologicalGroup B2] [CompactSpace B2] [T2Space B2]
    [TotallyDisconnectedSpace B2] (J2 : Type) (pr2 : B2 →* Γ) (C2 : Cv p pr2.ker B2 J2) (y2 : J2 → pr2.ker) (h2 : ℤ_[p]ˣ) (g2 m2 : ℕ)
    (α2 β2 : Fin g2 → pr2.ker) (ev2 : Fin m2 ≃ J2) (c2 : J2) (s2 : C2.M), CurveSurfaceGroup.Eps p ε → Coc θ →
    IsProPMarkedCurveGroup pr1 C1 ε y1 h1 α1 β1 ev1 → IsProPMarkedCurveGroup pr2 C2 ε y2 h2 α2 β2 ev2 → C1.Par c1 s1 → C2.Par c2 s2 →
    ∃ (O1 : ValuationSubring (Fx C1.π)) (O2 : ValuationSubring (Fx C2.π)) (κ1 : B1 → ℤ_[p]) (κ2 : B2 → ℤ_[p])
      (Q : Subgroup (B1 × B2)), C1.IsPlaceWithCyclicStabiliser pr1.ker.subtype c1 (y1 c1) O1 ∧ C2.IsPlaceWithCyclicStabiliser pr2.ker.subtype c2 (y2 c2) O2 ∧
      C1.Kap ε O1 s1 κ1 ∧ C2.Kap ε O2 s2 κ2 ∧ IsEdgeExtension pr1 pr2 (y1 c1) (y2 c2) Q ∧
      ∀ η ∈ Q, θ (pr1 η.1) = h1 * κ1 η.1 + h2 * κ2 η.2

end
end AbsoluteGrothendieck.NodalDataConverse
