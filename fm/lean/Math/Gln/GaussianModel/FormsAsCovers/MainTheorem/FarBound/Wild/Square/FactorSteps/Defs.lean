import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.ModulusBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.Atlases
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.TranslationDirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.BaseMajorant
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.TotalSpaceSymmetry

noncomputable section

namespace FormsAsCovers.Summit.Far.WingBlurStep

open Transport Filter Topology Set Main Summit.Boundary Joint
open Fibres (FactorWithLines)
open Grand (resGL)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Cover.Model (Special)

variable {P : Type} [Divisors P] {d : ℕ} (X : Summit.Model P d) {X₁ : Summit.Model P d} (F : Robustness.Factor X₁) (𝓖 : Filter (P → P)) (A R size : P → ℝ)

def IsFinite (d : ℕ) {I : Type} {H : (convex P).Convex} (S : Robustness.Scale I H) (Z : Deg H) : Prop := ∀ (X' : Summit.Model P d) [NeZero d] ⦃u : Deg H⦄ ⦃ν : I → ℝ⦄ ⦃c : ℝ⦄,
  IsAmple (X'.self.all.rich H) u → Diagonal.IsLarge u.1 → 0 < c → (∀ᶠ i in S.l, c * S.N i ≤ ν i) → Diagonal.NearlyFinite X' 𝓖 S.l (u + ν · • Z) S.t

def StepAt {H : (convex P).Convex} (β : Set (P → P)) (U V : Deg H) (K c b Δ ε δ l : ℝ) : Prop := ∀ r, ∀ k ≥ 1, ∃ k' ≥ 1, ∀ ⦃Z : Deg H⦄, Z.1 ∈ F.bases →
  size ≤ Z.1 → ∀ ⦃I : Type⦄ (S : Robustness.Scale I H), F.IsGood S U Z β b Δ ε → IsFinite 𝓖 d S Z →
    (∃ z : I → Deg H, (∀ i, (z i).1 ∈ S.𝒵 i) ∧ F.IsGood { S with 𝒵 := fun i => {(z i).1} } U Z β b Δ ε) → (∀ᶠ i in S.l, AreSmall X.self (S.𝒵 i) ((Δ * S.N i) • Z)) →
    ∀ x > (0 : ℝ), ∀ x' ∈ Icc x 1, ∀ a ≥ 1,
      letI w i := x' • R + (x * S.N i) • Z.1
      (∀ᶠ i in S.l, Bound X₁ (S.t i) (S.𝒵 i) ((2⁻¹ : ℝ) • (V + S.N i • Z)) (A + w i) root k' a) →
        ∀ᶠ i in S.l, BoundOn X (S.t i) (S.𝒵 i) (K • (V + S.N i • Z)) (x • A + w i) r k (c * a) (IsEven (l • R) δ)

def Step : Prop := ∀ m : ℝ, ∃ c ≥ 1, ∃ K ≥ 1, ∀ b > 0, ∃ ε > 0, ∃ δ > 0, ∀ β ∈ F.moves, ∀ l ∈ Ioc 0 δ, ∃ᶠ j in atTop, ∀ᶠ H in Fibres.polars P,
  majorant ≤ H.1 → (∀ ρ ∈ β, Summit.Robustness.SameDegrees H H ρ) → X.IsBig H.1 →
  ∀ ⦃U : Deg H⦄, IsAmple (X.self.all.rich H) U → U.1 ∈ Icc majorant (m • majorant) → IsConvex (U.1 - (A + R)) →
    ∀ s > (0 : ℝ), ∃ y ∈ Ioc (0 : ℝ) 1, ∀ ⦃V : Deg H⦄, V.1 = F.Q j + y • U.1 + R → ∀ᶠ Δ in 𝓝[>] 0, StepAt X F 𝓖 A R (s • size) β U V K c b Δ ε δ l

variable {G : Given} {C : Choices G} {X} [NeZero d] (w : FactorWithLines C.pr C.total X) (X₁) (Λ : Subgroup (Special G.n)) (pr : P → C.T.P) (turn : Special G.n → P → P)

def lower : P → ℝ := (C.T.innerBase C.target.square.full).size ∘ w.σ + ((Five.coords w).map abs).sum

def factor (Θ : Robustness.Polytopes.Thetas G.n) (slack : ℝ) : Robustness.Factor X₁ :=
  ⟨(Θ.Q (C.pr · |>.chain) · ∘ pr), {W | IsConvex W ∧ 0 ≤ W}, {u | (∃ s, Long.Plain w s u) ∧ ∃ a > (0 : ℝ), lower w ≤ a • u},
    (comap (resGL G.n ·.toGL) (𝓝 1) ⊓ 𝓟 Λ).map turn, ∅, ∅, slack⟩

def Steps {α : Type} (all : (α → Special G.n) → P → P) (R : P → ℝ) : Prop :=
  ∃ Θ, ∀ slack, Step X (factor X₁ w Λ pr turn Θ slack) ((𝓝 1 ⊓ 𝓟 {g | ∀ i, g i ∈ Λ}).map all) (majorant ∘ pr) R (lower w)

variable (C) in
abbrev turnOne (g : Special G.n) : C.One → C.One := Prod.map (Prod.map (g⁻¹ • ·) id) id

variable (C) in
abbrev turnBoth (g : Fin 2 → Special G.n) : C.Two → C.Two := Prod.map (Prod.map (Prod.map (Prod.map (Total.turn g⁻¹) id) id) id) id

variable (C) in
abbrev turnTwo (i : Fin 2) (g : Special G.n) : C.Two → C.Two := turnBoth C (Pi.mulSingle i g)

variable (G) in
def HasSteps : Prop := ∃ Λ : Scene G → Subgroup (Special G.n), (∀ Y, Countable (Λ Y)) ∧ ∀ᶠ C : Choices G in Main.choices G, ∀ᶠ A in atlases C.toScene,
  letI C' : Choices G := { C with atlases := A }; ∀ [C'.HasGrids], (∀ a, Steps C.one (C'.oneFactorWithLines a) (Λ C.toScene) (·.1.1) (turnOne C) (fun g : Unit → _ => turnOne C (g ())) 0) ∧
    ∀ a i, Steps C.two (C'.wings a) (Λ C.toScene) (C.side i · |>.1.1) (turnTwo C i) (turnBoth C) (majorant ∘ (C.side (1 - i) · |>.1.1))

end FormsAsCovers.Summit.Far.WingBlurStep
