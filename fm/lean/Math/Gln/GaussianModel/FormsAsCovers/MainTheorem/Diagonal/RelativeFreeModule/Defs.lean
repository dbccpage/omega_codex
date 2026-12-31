import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Defs
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ApproximateSectionSystems

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Set
open Submodule (span)
open FormsAsCovers.Blur.True (Close)
open scoped Pointwise

variable {P : Type} [Divisors P] {d : ℕ} (X : Model P d)

structure Fibration where
  Ω : Type
  L : Type
  [ground : OpField Ω]
  [field : OpField L]
  [consts : Consts X.k Ω]
  [points : HasPoints X.k Ω]
  [lower : Consts Ω X.F]
  [upper : Consts L X.F]
  tower (a : X.k) : emb Ω X.F (emb X.k Ω a) = emb X.k X.F a
  le : range (emb Ω X.F) ⊆ range (emb L X.F)
  V : Type
  [group : AddCommGroup V]
  [module : Module ℚ V]
  e : ℕ
  chart : Chart X.k Ω V e
  stage : ℕ
  exp : V →+ X.E stage
  maps : chart.Maps (X.chart stage) (emb Ω X.F) exp
  box : Fin e → V
  vol_box : 0 < chart.variety.vol (∑ i, Toric.seg (box i))
  big : ∃ c > 0, ∀ b : ℕ, c * b ^ e ≤ X.vol (X.first + (b : ℝ) • fun p => ∑ i, max (X.val stage p (exp (box i))) 0)
  ratio {N : Set Ω} : N.Finite → Powers.IsRatio (chart.pads X.k) N
  descends {D} {ε : ℝ} : IsConvex D → 0 < ε → ∀ᶠ N in X.systems D, ∀ g ∈ N, ∀ Λ > 0, excess Ω Λ N (ideal Ω g) ≤ excess L Λ N (ideal L g) + ε

namespace Fibration

attribute [instance] ground field consts points lower upper group module

variable {X} (B : Fibration X)

abbrev cube : Val B.V → ℝ := ∑ i, Toric.seg (B.box i)

def Z (p : P) : ℝ := ∑ i, max (X.val B.stage p (B.exp (B.box i))) 0

def Grows (Q : Set X.F → ℝ → Prop) : Prop := ∀ δ > 0, ∀ U ∈ X.systems 0, ∃ C, ∀ᶠ N in X.systems 0, ∃ R ∈ U, ∃ μ > 0,
  Q R μ ∧ 1 - δ ≤ excess B.L μ R ∅ ∧ excess B.L (C * μ) (tens N R) ∅ ≤ δ

structure Square where
  G : Type
  [field : OpField G]
  [consts : Consts X.F G]
  [serves : Serves X.F G]
  x : X.F →ₒ G
  agree (a : B.L) : x (emb B.L X.F a) = emb X.F G (emb B.L X.F a)
  le {N : Set X.F} {Λ : ℝ} : N.Finite → 0 < Λ → excess B.L Λ N ∅ ≤ excess X.F Λ (x '' N) ∅

namespace Square

attribute [instance] field consts serves

variable {B} (S : B.Square)

abbrev y : X.F →ₒ S.G := emb X.F S.G

structure Slight where
  Is : ℝ → Set S.G → Prop
  mono {ε δ N N'} : ε ≤ δ → N' ⊆ N → Is ε N → Is δ N'
  union {ε δ N N'} : Is ε N → Is δ N' → Is (ε + δ) (N ∪ N')
  copy (g : 𝔖) {ε N} : Is ε N → Is ε ((g • ·) '' N)
  mul (a : X.F) {ε N} : Is ε N → Is ε ((S.x a * ·) '' N)
  of_span {ε} {N N' : Set S.G} : N'.Finite → N' ⊆ span X.Fᵐᵒᵖ N → Is ε N → Is ε N'
  times {ε N} {M : Set X.F} : N.Finite → M.Finite → Is ε N → Is ε (tens N (S.x '' M))
  left (w : X.F) {M : Set X.F} : M.Finite → Is ‖w‖ ((fun a => S.x (w * a)) '' M)
  right (w : X.F) {g} : g ∈ span X.Fᵐᵒᵖ (range S.x) → Is ‖w‖ {g * S.y w}
  poly {ε N} : Is ε N → N ⊆ span X.Fᵐᵒᵖ (range S.x)

namespace Slight

variable {S} (C : S.Slight)

def Thick (γ : ℝ) (R : Set X.F) (μ : ℝ) : Prop := ∀ N, N.Finite → C.Is γ N → ∀ w : X.F, ‖w‖ ≤ γ →
  .ofReal (γ * μ) ≤ Rk (span X.Fᵐᵒᵖ (S.x '' (od '' R))) (span X.Fᵐᵒᵖ (tens N (range S.x)) ⊔ ideal X.F (S.x w))

def Certifies (K : Type) [OpField K] [Consts K S.G] (F₁ : Set X.F) (U : Set (Set X.F)) (ε δ : ℝ) (n : ℕ) (g E : ℕ → Set S.G) : Prop :=
  ∃ A : Set X.F, (∃ V ∈ U, V ⊆ F₁ ∧ A ⊆ span B.Lᵐᵒᵖ V ∧ S.x '' A ⊆ span Kᵐᵒᵖ (S.x '' V)) ∧
    ∃ κ > 0, 1 - ε ≤ excess B.L κ A ∅ ∧ ∃ M ⊆ F₁, M.Finite ∧ A ⊆ M ∧ ∃ N : Set S.G, N.Finite ∧ N ⊆ span Kᵐᵒᵖ (S.x '' F₁) ∧ C.Is δ N ∧
    ∑ i ∈ .range n, Rk (span Kᵐᵒᵖ (tens (E i) (tens (g i) (S.x '' M))))
      (span Kᵐᵒᵖ (N ∪ od '' tens (⋃ j ∈ Ioc i n, g j) (S.x '' M))) ≤ .ofReal (ε * κ)

end Slight

end Square

end Fibration

end FormsAsCovers.Summit.Diagonal
