import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Basic

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology Set

section
variable {X : Type} [TopologicalSpace X]
def DiscretePathClasses (x y : X) : Set (PathGroupoidUniversalGroup X) := range (discretePathClass : Path x y → PathGroupoidUniversalGroup X)
def DiscreteFundamentalGroup (x : X) : Subgroup (PathGroupoidUniversalGroup X) := Subgroup.closure (DiscretePathClasses x x)
variable {H : Type} [Group H]
def Coc (φ : X → X → H) : Prop := ∀ p, ∀ᶠ q in 𝓝 p, ∀ᶠ r in 𝓝 q, φ p r = φ q r * φ p q
def Prim {Z : Type} [TopologicalSpace Z] (φ : X → X → H) (f : Z → X) (ψ : Z → H) : Prop :=
  ∀ t, ∀ᶠ s in 𝓝 t, ψ s = φ (f t) (f s) * ψ t
def IsHol (φ : X → X → H) (h : PathGroupoidUniversalGroup X →* H) : Prop := ∀ (x y : X) (γ : Path x y),
  (∃ ψ, Prim φ γ ψ) ∧ ∀ ψ, Prim φ γ ψ → h (discretePathClass γ) = ψ 1 * (ψ 0)⁻¹
def hol (φ : X → X → H) : PathGroupoidUniversalGroup X →* H := Classical.epsilon (IsHol φ)
@[reducible] def covT (φ : X → X → H) (F : Type) [MulAction H F] : TopologicalSpace (X × F) where
  IsOpen U := ∀ w ∈ U, ∀ᶠ q in 𝓝 w.1, (q, φ w.1 q • w.2) ∈ U
  isOpen_univ := fun _ _ => Eventually.of_forall fun _ => trivial
  isOpen_inter := fun _ _ h k w hw => (h w hw.1).and (k w hw.2)
  isOpen_sUnion := fun _ h w ⟨U, hU, hw⟩ => (h U hU w hw).mono fun _ m => ⟨U, hU, m⟩
def KillsLoopsIn (k : PathGroupoidUniversalGroup X →* H) (V : Set X) : Prop :=
  ∀ (x : X) (γ : Path x x), range γ ⊆ V → k (discretePathClass γ) = 1
def Nice (X : Type) [TopologicalSpace X] : Prop :=
  LocallyPathConnectedSpace X ∧ ∀ p : X, ∃ V ∈ 𝓝 p, KillsLoopsIn (MonoidHom.id _) V
def HasSimplyConnectedBasis (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Set X), U ∈ nhds x → ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ SimplyConnectedSpace V
def IsLocallyNonseparatingDenseOpen (W : Set X) : Prop :=
  IsOpen W ∧ ∀ p, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ IsPathConnected (V ∩ W)
def sv (W : Set X) : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
end

def UBas : Prop := ∀ (X : Type) [TopologicalSpace X],
  (∀ x : X, (DiscreteFundamentalGroup x : Set (PathGroupoidUniversalGroup X)) = DiscretePathClasses x x) ∧
  (∀ (x y : X) (p q : Path x y), discretePathClass p = discretePathClass q → p.Homotopic q) ∧
  (∀ x : X, ∃ (r : PathGroupoidUniversalGroup X →* DiscreteFundamentalGroup x) (t : X → PathGroupoidUniversalGroup X), t x = 1 ∧ ∀ y z, ∀ g ∈ DiscretePathClasses y z,
    (Joined x y → t y ∈ DiscretePathClasses x y ∧ r g = (t z)⁻¹ * g * t y) ∧ (¬ Joined x y → r g = 1))
def NiceOf : Prop := ∀ (X : Type) [TopologicalSpace X], HasSimplyConnectedBasis X → Nice X ∧
  (∀ W : Set X, IsOpen W → HasSimplyConnectedBasis W) ∧
  ∀ (Y : Type) [TopologicalSpace Y] (p : Y → X), IsLocalHomeomorph p → HasSimplyConnectedBasis Y
def PiHat : Prop := ∀ (X : Type) [TopologicalSpace X] (x : X),
  Function.Injective (Hat.map (DiscreteFundamentalGroup x).subtype) ∧ range (Hat.map (DiscreteFundamentalGroup x).subtype) = P x x
def Sep : Prop := ∀ (X : Type) [TopologicalSpace X] (x y x' y' : X), ∀ g ∈ P x y, g ∈ P x' y' →
  (x = x' ∧ y = y') ∨ (x = y ∧ x' = y' ∧ g = 1)
def KerCl : Prop := ∀ (X H : Type) [TopologicalSpace X] [Group H] (k : PathGroupoidUniversalGroup X →* H) (x : X),
  (∀ y, Hat.map k '' P x y = closure (Hat.of '' (k '' DiscretePathClasses x y))) ∧
  (Function.Injective (Hat.map ((DiscreteFundamentalGroup x).map k).subtype) →
    {g ∈ P x x | Hat.map k g = 1} = closure (Hat.of '' {u ∈ DiscretePathClasses x x | k u = 1}))
def PathFunctorExtendsToGroupHom : Prop := ∀ (X L : Type) [TopologicalSpace X] [Group L] [TopologicalSpace L]
  [IsTopologicalGroup L] [CompactSpace L] [TotallyDisconnectedSpace L] (S : Set X)
  (e : X → X → G X → L), (∀ x ∈ S, ∀ y ∈ S, ContinuousOn (e x y) (P x y)) →
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ p ∈ P x y, ∀ q ∈ P y z, e x z (q * p) = e y z q * e x y p) →
  ∃ E : G X →ₜ* L, ∀ x ∈ S, ∀ y ∈ S, EqOn E (e x y) (P x y)
def HomotopyStatement : Prop := ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f g : C(X, Y))
  (F : f.Homotopy g) (x y : X),
  (∀ p ∈ DiscretePathClasses x y, umap g p * discretePathClass (F.evalAt x) = discretePathClass (F.evalAt y) * umap f p) ∧
  ∀ p ∈ P x y, profinitePathMap g p * cls (F.evalAt x) = cls (F.evalAt y) * profinitePathMap f p
def Cvx : Prop := ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (c : V → Prop) (K : Set V),
  Convex ℝ K → (∀ v ∈ K, c v) → KillsLoopsIn (MonoidHom.id (PathGroupoidUniversalGroup (Subtype c))) (Subtype.val ⁻¹' K)
def ProductStatement : Prop := ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (v w : X × Y),
  BijOn (fun g => (umap ContinuousMap.fst g, umap ContinuousMap.snd g)) (DiscretePathClasses v w)
    (DiscretePathClasses v.1 w.1 ×ˢ DiscretePathClasses v.2 w.2) ∧
  BijOn (fun g => (profinitePathMap ContinuousMap.fst g, profinitePathMap ContinuousMap.snd g)) (P v w)
    (P v.1 w.1 ×ˢ P v.2 w.2)

def Ini : Prop := ∀ (X : Type) [TopologicalSpace X] (x y : X) (γ : Path x y),
  ∃ κ : unitInterval → PathGroupoidUniversalGroup X, κ 0 = 1 ∧ κ 1 = discretePathClass γ ∧ ∀ t, κ t ∈ DiscretePathClasses x (γ t) ∧ ∀ U ∈ 𝓝 (γ t),
    ∀ᶠ s in 𝓝 t, ∃ δ : Path (γ t) (γ s), range δ ⊆ U ∧ κ s = discretePathClass δ * κ t
def HolCov : Prop := ∀ (X H F : Type) [TopologicalSpace X] [Group H] [MulAction H F]
  (φ : X → X → H), Coc φ → @IsCoveringMap _ _ (covT φ F) _ Prod.fst ∧
  ∀ (Z : Type) [TopologicalSpace Z] (f : Z → X) (ψ : Z → F), Continuous f →
    (@Continuous _ _ _ (covT φ F) (fun z => (f z, ψ z)) ↔
      ∀ t, ∀ᶠ s in 𝓝 t, ψ s = φ (f t) (f s) • ψ t)
def Hol : Prop := ∀ (X H : Type) [TopologicalSpace X] [Group H] (φ : X → X → H), Coc φ →
  IsHol φ (hol φ)
def HolOf : Prop := ∀ (X H L : Type) [TopologicalSpace X] [Group H] [Group L] (φ : X → X → H)
  (h : PathGroupoidUniversalGroup X →* H) (k : PathGroupoidUniversalGroup X →* L) (ρ : H →* L) (t : X → L), IsHol φ h →
  (∀ p, ∃ U ∈ 𝓝 p, ∀ (q : X) (γ : Path p q), range γ ⊆ U →
    k (discretePathClass γ) = t q * ρ (φ p q) * (t p)⁻¹) →
  ∀ x y, ∀ g ∈ DiscretePathClasses x y, k g = t y * ρ (h g) * (t x)⁻¹
def HolNat : Prop := ∀ (X Y H L : Type) [TopologicalSpace X] [TopologicalSpace Y] [Group H]
  [Group L] (φ : X → X → H) (φ' : Y → Y → L) (h : PathGroupoidUniversalGroup X →* H) (h' : PathGroupoidUniversalGroup Y →* L) (f : C(X, Y))
  (ρ : H →* L) (t : X → L), IsHol φ h → IsHol φ' h' →
  (∀ p, ∀ᶠ q in 𝓝 p, φ' (f p) (f q) = t q * ρ (φ p q) * (t p)⁻¹) →
  ∀ x y, ∀ g ∈ DiscretePathClasses x y, h' (umap f g) = t y * ρ (h g) * (t x)⁻¹
def UniquePathLifting : Prop := ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (p : C(Y, X)),
  IsCoveringMap p → ∀ (y : Y) (x' : X), ∀ g ∈ DiscretePathClasses (p y) x',
    ∃! w : Y × PathGroupoidUniversalGroup Y, p w.1 = x' ∧ w.2 ∈ DiscretePathClasses y w.1 ∧ umap p w.2 = g
def QuotientCoveringDeckCharacter : Prop := ∀ (X Y Γ : Type) [TopologicalSpace X] [TopologicalSpace Y] [Group Γ]
  [MulAction Γ Y] (p : C(Y, X)), IsQuotientCoveringMap p Γ → ∀ s : X → Y, (∀ x, p (s x) = x) →
  ∃ o : PathGroupoidUniversalGroup X →* Γ, ∀ (y y' : Y) (g g' : Γ), y = g • s (p y) → y' = g' • s (p y') →
    ∀ h ∈ DiscretePathClasses y y', o (umap p h) = g'⁻¹ * g
def CovEx : Prop := ∀ (X F : Type) [TopologicalSpace X] (k : PathGroupoidUniversalGroup X →* Equiv.Perm F), Nice X →
  ∃ (Y : Type) (_ : TopologicalSpace Y) (p : C(Y, X)) (c : Y → F), IsCoveringMap p ∧
    Function.Bijective (fun y => (p y, c y)) ∧
    ∀ y y', ∀ h ∈ DiscretePathClasses y y', k (umap p h) (c y) = c y'
def FillExt : Prop := ∀ (X H : Type) [TopologicalSpace X] [Group H] (W : Set X)
  (k : PathGroupoidUniversalGroup W →* H), IsLocallyNonseparatingDenseOpen W → (∀ p : X, ∃ V ∈ 𝓝 p, KillsLoopsIn k (Subtype.val ⁻¹' V)) →
  ∃ k' : PathGroupoidUniversalGroup X →* H, k'.comp (umap (sv W)) = k
def FillOn : Prop := ∀ (X : Type) [TopologicalSpace X] (W : Set X), Nice X → IsLocallyNonseparatingDenseOpen W → ∀ x y : W,
  SurjOn (umap (sv W)) (DiscretePathClasses x y) (DiscretePathClasses x.1 y.1) ∧ SurjOn (profinitePathMap (sv W)) (P x y) (P x.1 y.1)
def FillKer : Prop := ∀ (X : Type) [TopologicalSpace X] (W : Set X), Nice X → Nice W → IsLocallyNonseparatingDenseOpen W →
  ∀ (x : W) (N : Subgroup (G W)), IsClosed (N : Set (G W)) →
  (∀ p ∉ W, ∃ V ∈ 𝓝 p, ∀ (w : W) (γ : Path w w) (t : Path x w), range γ ⊆ Subtype.val ⁻¹' V →
    (cls t)⁻¹ * cls γ * cls t ∈ N) →
  ∀ g ∈ P x x, profinitePathMap (sv W) g = 1 → g ∈ N
def Thin : Prop := ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (U : Set V), IsOpen U →
  HasSimplyConnectedBasis U ∧ ∀ h : V → ℂ, AnalyticOnNhd ℂ h U → (∀ p ∈ U, ∃ᶠ q in 𝓝 p, h q ≠ 0) →
    IsLocallyNonseparatingDenseOpen {p : U | h p ≠ 0}
def Circ {c : ℂ → Prop} (z : ℂ) {u : Subtype c} (γ : Path u u) : Prop := ∀ s : unitInterval,
  (γ s).1 = z + Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) * (u.1 - z)
def AnnulusLoopsArePowersOfCircle : Prop := ∀ (c : ℂ → Prop) (z : ℂ) (R : Set ℝ), OrdConnected R → 0 ∉ R →
  (∀ w, ‖w - z‖ ∈ R → c w) → ∀ (u : Subtype c) (γ δ : Path u u), Circ z γ →
  (∀ s, ‖(δ s).1 - z‖ ∈ R) → ∃ m : ℤ, discretePathClass δ = discretePathClass γ ^ m

structure PathGroupTopologyFacts : Prop where
  hUBas : UBas
  hNiceOf : NiceOf
  hPiHat : PiHat
  hSep : Sep
  hKerCl : KerCl
  hGExt : PathFunctorExtendsToGroupHom
  homotopy_holds : HomotopyStatement
  convex_holds : Cvx
  productStatement₂ : ProductStatement
  ini_holds : Ini
  hHolCov : HolCov
  hHol : Hol
  hHolOf : HolOf
  hHolNat : HolNat
  hCovD : UniquePathLifting
  hCovQ : QuotientCoveringDeckCharacter
  hCovEx : CovEx
  hFillExt : FillExt
  hFillOn : FillOn
  hFillKer : FillKer
  hThin : Thin
  hRing1 : AnnulusLoopsArePowersOfCircle

end PadicSections.GrothendieckTeichmullerTheory.T
