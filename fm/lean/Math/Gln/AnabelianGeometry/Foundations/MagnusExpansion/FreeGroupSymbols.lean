import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FreeGroupStatement

namespace PadicSections
namespace MagnusFiltration

def freeMonoidWordWeight {X : Type} (wt : X → ℕ) (w : FreeMonoid X) : ℕ := (w.toList.map wt).sum

noncomputable def coef {X : Type} (P : FreeAlgebra ℤ X) (w : FreeMonoid X) : ℤ :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid P).coeff w

def word (R : Type) [CommSemiring R] {X : Type} (w : FreeMonoid X) : FreeAlgebra R X :=
  (w.toList.map (FreeAlgebra.ι R)).prod

noncomputable def cls (p : ℕ) {X : Type} (wt : X → ℕ) (m : ℕ) (P : FreeAlgebra ℤ X) :
    FreeAlgebra (ZMod p) X :=
  Finsupp.sum (FreeAlgebra.equivMonoidAlgebraFreeMonoid P).coeff fun w c =>
    if freeMonoidWordWeight wt w ≤ m then (((c / (p : ℤ) ^ (m - freeMonoidWordWeight wt w) : ℤ) : ZMod p)) • word (ZMod p) w
    else 0

def IsMagnusMap (p : ℕ) {X : Type} (wt : X → ℕ) {F : Type} [Group F] [TopologicalSpace F]
    (x : X → F) (n : ℕ) (φ : F →* (Trunc p wt n)ˣ) : Prop :=
  IsOpen (φ.ker : Set F) ∧
    ∀ i, ((φ (x i) : (Trunc p wt n)ˣ) : Trunc p wt n) = 1 + Trunc.X p wt n i

noncomputable def sig (p : ℕ) {X : Type} (wt : X → ℕ) {F : Type} [Group F] [TopologicalSpace F]
    (x : X → F) (m : ℕ) (f : F) : FreeAlgebra (ZMod p) X := by
  classical
  exact if h : ∃ (φ : F →* (Trunc p wt (m + 1))ˣ) (P : FreeAlgebra ℤ X),
      IsMagnusMap p wt x (m + 1) φ ∧ RingQuot.mkRingHom (TruncRel p wt (m + 1)) P =
        ((φ f : (Trunc p wt (m + 1))ˣ) : Trunc p wt (m + 1)) - 1
    then cls p wt m (Classical.choose (Classical.choose_spec h)) else 0

noncomputable def hpr (p : ℕ) {X : Type} (n : ℕ) :
    FreeAlgebra (ZMod p) X →ₗ[ZMod p] FreeAlgebra (ZMod p) X :=
  (FreeAlgebra.basisFreeMonoid (ZMod p) X).constr (ZMod p) fun w =>
    if w.toList.length = n then FreeAlgebra.basisFreeMonoid (ZMod p) X w else 0

noncomputable def weightEulerOperator (p : ℕ) {X : Type} (wt : X → ℕ) :
    FreeAlgebra (ZMod p) X →ₗ[ZMod p] FreeAlgebra (ZMod p) X :=
  (FreeAlgebra.basisFreeMonoid (ZMod p) X).constr (ZMod p) fun w =>
    (freeMonoidWordWeight wt w : ZMod p) • FreeAlgebra.basisFreeMonoid (ZMod p) X w

noncomputable def ιz (p : ℕ) (z : W p) : FreeAlgebra (ZMod p) Bool :=
  z.1 • FreeAlgebra.ι (ZMod p) true + z.2 • FreeAlgebra.ι (ZMod p) false

noncomputable def LieSymbolSpan (p : ℕ) {F : Type} [Group F] [TopologicalSpace F] (x : Bool → F) :
    Submodule (ZMod p) (FreeAlgebra (ZMod p) Bool) :=
  Submodule.span (ZMod p) {y | ∃ (m n : ℕ) (f : F), f ∈ Step p (fun _ => 1) x m ∧
    y = hpr p n (sig p (fun _ => 1) x m f)}

def TruncatedEqIffDvd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Type) (wt : X → ℕ) (n : ℕ) (P Q : FreeAlgebra ℤ X),
    RingQuot.mkRingHom (TruncRel p wt n) P = RingQuot.mkRingHom (TruncRel p wt n) Q ↔
      ∀ w, (p : ℤ) ^ (n - freeMonoidWordWeight wt w) ∣ coef (P - Q) w

def MagnusMapExistsUnique : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Type) [Finite X] (wt : X → ℕ), (∀ i, 1 ≤ wt i) →
    ∀ (F : Type) [Group F] [TopologicalSpace F] (x : X → F), IsPresented p F x ∅ →
    ∀ n, ∃ φ : F →* (Trunc p wt n)ˣ, IsMagnusMap p wt x n φ ∧ ∀ ψ, IsMagnusMap p wt x n ψ → ψ = φ

def MagnusFiltrationProperties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Type) [Finite X] (wt : X → ℕ), (∀ i, 1 ≤ wt i) →
    ∀ (F : Type) [Group F] [TopologicalSpace F] (x : X → F), IsPresented p F x ∅ →
    Antitone (Step p wt x) ∧ (∀ n, IsOpen (Step p wt x n : Set F)) ∧
    (∀ n, (Step p wt x n).Normal) ∧ Step p wt x 1 = ⊤ ∧
    (∀ a b, ⁅Step p wt x a, Step p wt x b⁆ ≤ Step p wt x (a + b)) ∧ (⨅ n, Step p wt x n) = ⊥

def FreeSymbolProperties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (X : Type) [Finite X] (wt : X → ℕ), (∀ i, 1 ≤ wt i) →
    ∀ (F : Type) [Group F] [TopologicalSpace F] (x : X → F), IsPresented p F x ∅ →
    (∀ m, ∀ f ∈ Step p wt x m, ∀ f' ∈ Step p wt x m,
      sig p wt x m (f * f') = sig p wt x m f + sig p wt x m f') ∧
    (∀ m, ∀ f ∈ Step p wt x m, sig p wt x m f = 0 ↔ f ∈ Step p wt x (m + 1)) ∧
    (∀ m, ∀ f ∈ Step p wt x m, sig p wt x (m + 1) (f ^ p) = sig p wt x m f) ∧
    (∀ i, sig p wt x (wt i) (x i) = FreeAlgebra.ι (ZMod p) i) ∧
    (∀ m, ∀ f ∈ Step p wt x m, ∀ w,
      (FreeAlgebra.basisFreeMonoid (ZMod p) X).repr (sig p wt x m f) w ≠ 0 →
        1 ≤ freeMonoidWordWeight wt w ∧ freeMonoidWordWeight wt w ≤ m)

def SymbolHomogeneousPartsLift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (F : Type) [Group F] [TopologicalSpace F]
    (x : Bool → F), IsPresented p F x ∅ →
    ∀ m n, ∀ f ∈ Step p (fun _ => 1) x m, ∃ c : FreeAlgebra ℤ Bool, AddModSq p c ∧
      hpr p n (sig p (fun _ => 1) x m f) = FreeAlgebra.lift ℤ (FreeAlgebra.ι (ZMod p)) c

def FreeWordData : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (F : Type) [Group F] [TopologicalSpace F]
    (x : Bool → F), IsPresented p F x ∅ →
    ∃ D : WordData p (FreeAlgebra (ZMod p) Bool) Bool, (∀ i, D.l i = FreeAlgebra.ι (ZMod p) i) ∧
      D.x = id ∧ D.pr = hpr p ∧ D.Lie = LieSymbolSpan p x

def PinnedActionLeadingPart : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (F : Type) [Group F] [TopologicalSpace F]
    (x : Bool → F), IsPresented p F x ∅ →
    ∀ (G : Type) [Group G] (α : G →* MulAut F), (∀ g, Continuous (α g)) →
    ∀ (a : G → ZMod p) (u : G → W p), Pin p x α a u →
    (∀ g h, a (g * h) = a g + a h) ∧ (∀ g h, u (g * h) = u g + u h) ∧
    ∀ g m, ∀ f ∈ Step p (fun _ => 1) x m, dev α g f ∈ Step p (fun _ => 1) x (m + 1) ∧
      sig p (fun _ => 1) x (m + 1) (dev α g f) =
        a g • weightEulerOperator p (fun _ => 1) (sig p (fun _ => 1) x m f) +
          (ιz p (u g) * sig p (fun _ => 1) x m f - sig p (fun _ => 1) x m f * ιz p (u g))

def DegreeOneSymbolCharacter : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (F : Type) [Group F] [TopologicalSpace F]
    (x : Bool → F), IsPresented p F x ∅ →
    ∀ N, 1 ≤ N → ∀ f ∈ Step p (fun _ => 1) x N, ∀ z : W p, sig p (fun _ => 1) x N f = ιz p z →
      ∀ ψ : F →* Multiplicative (ZMod (p ^ N)), IsOpen (ψ.ker : Set F) →
        Multiplicative.toAdd (ψ f) = (p : ZMod (p ^ N)) ^ (N - 1) *
          ((z.1.val : ZMod (p ^ N)) * Multiplicative.toAdd (ψ (x true)) +
           (z.2.val : ZMod (p ^ N)) * Multiplicative.toAdd (ψ (x false)))

end MagnusFiltration
end PadicSections
