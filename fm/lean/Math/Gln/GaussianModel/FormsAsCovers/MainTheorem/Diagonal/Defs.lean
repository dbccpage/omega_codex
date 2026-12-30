import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.SectionLimits

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span)
open scoped ENNReal Pointwise

variable {P : Type} [Divisors P] {d : ℕ} (X : Model P d)

local notation "𝔽" => X.self.Fn

def tight : Set 𝔽 := {s | ∀ ε > 0, ∃ D, IsConvex D ∧ ∃ τ ∈ secs X D, ∃ b ∈ secs X D, IsUnit τ ∧ ‖s * τ - b‖ ≤ ε}

variable {X} in
structure Letter (F₀ : Set 𝔽) where
  {k : ℕ}
  (a τ : Fin k → 𝔽)
  mem (j) : a j ∈ F₀
  deg : ∃ D, IsConvex D ∧ ∀ j, τ j ∈ secs X D

abbrev Letter.sum {X : Model P d} {F₀ : Set X.self.Fn} (a : Letter F₀) : X.self.Fn := ∑ j, a.a j * a.τ j

structure IsSlow (η : ℝ) (D : P → ℝ) (b : 𝔽) : Prop where
  fixed : ∃ c, ‖b - X.self.embed c‖ ≤ η ∧ X.self.IsNearly η D (X.self.embed c)
  den : ∃ σ ∈ secs X (η • X.first), IsUnit σ ∧ σ * b ∈ secs X (D + η • X.first)

structure Base where
  cone : PointedCone ℝ (P → ℝ)
  convex {E} : E ∈ cone → IsConvex E
  secs : (P → ℝ) → Set 𝔽
  le (E) : secs E ⊆ Diagonal.secs X E
  one {E} : 0 ≤ E → 1 ∈ secs E
  copy (γ : 𝔖) {E s} : s ∈ secs E → γ • s ∈ secs E
  mul {E E' s t} : s ∈ secs E → t ∈ secs E' → s * t ∈ secs (E + E')

structure Pairing where
  E : Type
  Φ : Type
  U : Type
  [field : OpField E]
  [values : OpField Φ]
  [group : AddCommGroup U]
  [left : Module E U]
  [right : Module Φᵐᵒᵖ U]
  [comm : SMulCommClass E Φᵐᵒᵖ U]
  (x y : 𝔽 →ₒ E)
  ι : 𝔽 →ₒ Φ
  consts : Subring Φ
  wide : (P → ℝ) → Set Φ
  seed : Set U

attribute [instance] Pairing.field Pairing.values Pairing.group Pairing.left Pairing.right Pairing.comm

namespace Pairing
variable {X} (S : Pairing X)

abbrev act (f : S.E) : S.U →ₗ[S.Φᵐᵒᵖ] S.U := DistribSMul.toLinearMap _ _ f

def lat (D : P → ℝ) : Set S.U := Set.image2 (S.x · • ·) (secs X D) S.seed

def gen (D : P → ℝ) : Submodule S.Φᵐᵒᵖ S.U := Rk.closure (span _ (S.lat D))

def all : Submodule S.Φᵐᵒᵖ S.U := Rk.closure (⨆ D, ⨆ _ : IsConvex D, S.gen D)

def ideal (N : Set S.E) : Submodule S.Φᵐᵒᵖ S.U := ⨆ f ∈ N, S.all.map (S.act f)

def poly (D D' : P → ℝ) : AddSubmonoid S.E := .closure (Set.image2 (S.x · * S.y ·) (secs X D) (secs X D'))

def terms (k : ℕ) (η : ℝ) (D D' : P → ℝ) : Set S.E :=
  {f | ∃ a b : Fin k → 𝔽, (∀ l, a l ∈ secs X D ∧ IsSlow X η D' (b l)) ∧ ∑ l, S.x (a l) * S.y (b l) = f}

def error {F₀ : Set 𝔽} (h : 𝔽 →ₒ 𝔽) (a : Letter F₀) : S.E := ev (∑ j, S.y (h (a.a j)) * S.x (a.τ j))

structure IsFree : Prop where
  finite {D} : IsConvex D → Rk (S.gen D) ⊥ ≠ ∞
  y_mem (s : 𝔽) (D) : (S.gen D).map (S.act (S.y s)) ≤ S.gen D
  copy (γ : 𝔖) (D N) : Rk (S.gen D) (S.ideal ((γ • ·) '' N)) = Rk (S.gen D) (S.ideal N)

structure Rule where
  (σ τ : 𝔽ˣ)
  B : Set S.E
  finite : B.Finite
  deg : ∃ D, IsConvex D ∧ σ.1 ∈ secs X D ∧ τ.1 ∈ secs X D ∧ B ⊆ S.poly D D

namespace Rule
variable {S} (p : S.Rule)

def den : S.Eˣ := .map S.x p.σ * .map S.y p.τ

def rel : Set S.E := (↑p.den⁻¹ * ·) '' p.B

abbrev ker : Submodule S.Φᵐᵒᵖ S.U := S.ideal p.rel

structure RuleLiesOnSites (T : Set Site) (p : S.Rule) : Prop where
  σ : Lies T p.σ.1 ∧ Lies T p.τ.1
  B : ∀ f ∈ p.B, Lies T f

def GeneratesSectionsModulo (D w : P → ℝ) (b : Set S.E) : Prop := ∀ s ∈ secs X D, p.den * S.x s ∈ AddSubmonoid.closure (Set.image2 (· * S.x ·) (b ∪ p.B) (secs X w))

end Rule

structure Contacts where
  Slight : ℝ → Set S.E → Prop
  empty : Slight 0 ∅
  mono {ε δ N N'} : ε ≤ δ → N' ⊆ N → Slight ε N → Slight δ N'
  union {ε δ N N'} : Slight ε N → Slight δ N' → Slight (ε + δ) (N ∪ N')
  copy (γ : 𝔖) {ε N} : Slight ε N → Slight ε ((γ • ·) '' N)
  thick : ∃ ε > 0, ∃ t : ℝ, ∀ p : S.Rule, Slight ε p.B → .ofReal ε ≤ Rk (S.gen (t • X.first)) p.ker

namespace Contacts
variable {S} (C : S.Contacts)

def TransfersDegree (D w : P → ℝ) : Prop := ∀ ε > 0, ∃ k, ∀ η > 0, ∃ (p : S.Rule) (u : 𝔽ˣ) (b : Fin k → S.E),
  ((∃ E, IsConvex E ∧ u.1 ∈ secs X E) ∧ ∃ a ∈ secs X (w + w), ∃ s, IsSlow X η w s ∧ p.den.1 = S.y u * (S.x a * S.y s)) ∧
  (∀ j, b j ∈ S.terms k η w (D + w)) ∧ p.GeneratesSectionsModulo D w (.range (S.y u * b ·)) ∧ C.Slight ε p.B ∧ ∀ j, S.y u * b j ∈ S.poly w (D + w + w)

def Freezes : Prop := ∀ ⦃p : S.Rule⦄ ⦃ε δ D₀ r⦄, IsConvex D₀ → C.Slight ε p.B → ε < δ → Rk (S.gen D₀) p.ker < r → ∃ k D, IsConvex D ∧ ∀ η > 0,
  ∃ (q : S.Rule) (u : 𝔽ˣ) (b : Fin k → S.E), q.RuleLiesOnSites (.range odd) ∧ C.Slight δ q.B ∧ S.y ↑u⁻¹ * q.den ∈ S.terms k η D D ∧ (∀ j, b j ∈ S.terms k η D D) ∧
    q.B = .range (S.y u * b ·) ∧ Rk ((S.gen D₀).map (S.act q.den)) (⨆ f ∈ q.B, (S.gen D).map (S.act f)) < r

def EventuallyExchanges (D : P → ℝ) (w : ℝ) : Prop := ∀ᶠ t : ℝ in atTop, C.TransfersDegree (t • D) ((w * t) • X.first)

def ExchangesWithinBase (B : Base X) : Prop := ∃ c : B.cone, ∀ ⦃D⦄, IsConvex D → ∀ E ∈ B.cone, ∀ w > (0 : ℝ), ∀ ε > 0, ∃ p : S.Rule,
  (p.B = ∅ ∧ ∃ g ∈ secs X (w • X.first), p.den.1 = S.x g) ∧ C.Slight ε p.B ∧ ∀ s ∈ secs X (D + E), p.den * S.x s ∈
    AddSubmonoid.closure (Set.image2 (· * S.x ·) (Set.image2 (S.x · * S.y ·) (secs X (w • X.first)) (B.secs (E + c)) ∪ p.B) (secs X (D + w • X.first)))

structure Point (t : ℝ) where
  T : Set Site
  N : Set S.E
  countable : T.Countable
  subset : T ⊆ .range odd
  lies : ∀ f ∈ N, Lies T f
  spans : Rk S.all (S.gen (t • X.first) ⊔ S.ideal N) = 0
  modulus {ε : ℝ} : 0 < ε → ∃ δ > 0, ∀ p : S.Rule, p.RuleLiesOnSites Tᶜ → C.Slight δ p.B →
    Rk S.all (S.ideal N) ≤ Rk (S.all.map (S.act p.den)) (S.ideal p.B ⊔ S.ideal N) + .ofReal ε

def HasLayers (F₀ : Set 𝔽) (β : Set (𝔽 →ₒ 𝔽)) : Prop := ∀ t > (0 : ℝ), ∀ ε > 0, ∃ D, IsConvex D ∧ ∀ J : C.Point t, ∃ η > 0, ∀ s : Finset (Letter F₀),
  ∑ a ∈ s, ‖a.sum‖ ≤ η → ∃ (n : ℕ) (g : ℕ → Finset S.E) (h : ℕ → β), 1 ∈ g 0 ∧ (∀ i < n, ↑(g i) ⊆ (S.poly D D : Set S.E)) ∧
    (∀ i, ∀ f ∈ g i, Lies (.range odd \ J.T) f) ∧ (S.ideal (g n) ≤ S.all ∧ Rk (S.ideal (g n)) (S.ideal J.N) ≤ .ofReal ε) ∧
    ∑ i ∈ Finset.range n, Rk (⨆ a ∈ s, ⨆ f ∈ g i, (S.gen (t • X.first)).map (S.act (S.error (h i) a * f))) (S.ideal (J.N ∪ ⋃ j ∈ Set.Ioc i n, g j)) ≤ .ofReal ε

end Contacts

section
variable {R N : Type} [Ring R] [AddCommGroup N] [Module R N] [Module S.Φ N] [SMulCommClass S.Φ R N]

def times (s : Set 𝔽) (Z : Submodule R N) : Submodule R N := ⨆ a ∈ s, Z.map (DistribSMul.toLinearMap R N (S.ι a))

def spread (E : P → ℝ) (Z : Submodule R N) : Submodule R N := ⨆ φ ∈ S.wide E, Z.map (DistribSMul.toLinearMap R N φ)

def IsFull (Z : Submodule R N) : Prop := ∀ c ∈ S.consts, ∀ ξ ∈ Z, c • ξ ∈ Z

variable (R N) in
structure Product where
  A : Type
  [group : AddCommGroup A]
  [left : Module S.E A]
  [right : Module R A]
  [comm : SMulCommClass S.E R A]
  mul : S.U →+ N →ₗ[R] A
  smul_mul (f : S.E) (u ξ) : mul (f • u) ξ = f • mul u ξ
  mul_smul (φ : S.Φ) (u ξ) : mul (op φ • u) ξ = mul u (φ • ξ)

attribute [instance] Product.group Product.left Product.right Product.comm

namespace Product
variable {S} (T : S.Product R N) (G : Gauge R) (B : Base X)

abbrev act (f : S.E) : T.A →ₗ[R] T.A := DistribSMul.toLinearMap _ _ f

def prod (L : Set S.U) (Z : Submodule R N) : Submodule R T.A := ⨆ u ∈ L, Z.map (T.mul u)

structure IsFlat (c : (P → ℝ) → ℝ → B.cone) : Prop where
  positive (L : Set S.U) (W : Submodule S.Φᵐᵒᵖ S.U) {Z} : S.IsFull Z → Rk (span S.Φᵐᵒᵖ L) W * G Z ⊥ ≤ G (T.prod L Z) (T.prod W ⊤)
  y_le {s} (D) {Z Z'} : S.IsFull Z → S.IsFull Z' → S.times {s} Z ≤ Z' → G (T.prod (S.lat D) Z) ⊥ ≠ ∞ →
    G ((T.prod (S.lat D) Z).map (T.act (S.y s))) (T.prod (S.lat D) Z') = 0
  inf_le (W W' : Submodule S.Φᵐᵒᵖ S.U) : T.prod W ⊤ ⊓ T.prod W' ⊤ ≤ T.prod (Rk.closure W ⊓ Rk.closure W') ⊤
  lift (f : N →ₗ[R] N) : (∀ (φ : S.Φ) ξ, f (φ • ξ) = φ • f ξ) → ∃ g : T.A →ₗ[R] T.A, ∀ u ξ, g (T.mul u ξ) = T.mul u (f ξ)
  slopes {D} {ε : ℝ} (s : Finset (𝔽 × Submodule R N)) : IsConvex D → 0 < ε → (∀ p ∈ s, S.IsFull p.2 ∧ G (S.spread (c D ε) p.2) ⊥ ≠ ∞) →
    G (⨆ p ∈ s, (T.prod (S.lat D) p.2).map (T.act (S.y p.1))) ⊥ ≤
      (Rk (S.gen D) ⊥ + .ofReal ε) * G (⨆ p ∈ s, S.times {p.1} (S.spread (c D ε) p.2)) ⊥

end Product
end

end Pairing

structure Flow (B : Base X) (t : ℝ) where
  hom : 𝔽 →ₒ 𝔽
  bijective : Function.Bijective hom
  secs {D s} : hom s ∈ secs X (t • D) ↔ s ∈ secs X D
  base {D s} : hom s ∈ B.secs (t • D) ↔ s ∈ B.secs D

end FormsAsCovers.Summit.Diagonal
