import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.Statement

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing
open Polynomial Filter Topology
noncomputable section

section Alg
variable {E : Type} [NormedRing E] [NormedAlgebra ℂ E]
def SecAt (J : E) (F : ℂ → E) (u0 : ℂ) : Prop :=
  AnalyticAt ℂ (fun u : ℂ => if u.re ≤ u0.re then F u else F u * J) u0
def BdAt (F : ℂ → E) (d : ℂ) : Prop := ∃ C : ℝ, ∀ᶠ u in 𝓝[≠] d, ‖F u‖ ≤ C
def IsNormalizedLog (P N : E) : Prop := NormedSpace.exp ((2 * (Real.pi : ℂ) * Complex.I) • N) = P ∧
  ∃ C : ℝ, ∀ w : ℂ, ‖NormedSpace.exp (w • N)‖ ≤ C * (1 + Real.exp w.re)
end Alg

open Classical in
def jmp {M : Type} [One M] {m : ℕ} (a : Fin m → ℂ) (g : Fin m → M) (u : ℂ) : M :=
  if h : ∃ i : Fin m, u.re = (a i).re ∧ u.im < (a i).im then g h.choose else 1

def Log_Cut : Prop := ∀ (E : Type) [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] (P : E) (e : ℕ), 0 < e → P ^ e = 1 →
    ∃ N : E, IsNormalizedLog P N
def Loc_Cut : Prop := ∀ (E : Type) [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] (P N : E) (a : ℂ) (al : ℝ),
    IsNormalizedLog P N → al < a.re → ∃ Ps : ℂ → E,
      (∀ u : ℂ, al < u.re → u ≠ a → (u.re = a.re → u.im < a.im → SecAt P Ps u) ∧
        (¬ (u.re = a.re ∧ u.im < a.im) → AnalyticAt ℂ Ps u)) ∧
      (∀ u : ℂ, IsUnit (Ps u)) ∧ BdAt Ps a ∧
      ∀ s t : ℝ, al ≤ s → (t < a.re ∨ a.re < s) → BanachHolomorphicSplitting.GG (BanachHolomorphicSplitting.OpenVerticalStrip s t) Ps
def Strip_Cut : Prop := ∀ (E : Type) [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] (m : ℕ) (a : Fin m → ℂ)
    (P : Fin m → E) (al be : ℝ), StrictMono (fun i : Fin m => (a i).re) →
    (∀ i : Fin m, al < (a i).re ∧ (a i).re < be) → (∀ i : Fin m, ∃ N : E, IsNormalizedLog (P i) N) →
    ∃ Ph : ℂ → E,
      (∀ u : ℂ, al < u.re → u.re < be → u ∉ Set.range a → SecAt (jmp a P u) Ph u ∧ IsUnit (Ph u)) ∧
      ∀ i : Fin m, BdAt Ph (a i)
def Far_Cut : Prop := ∀ (E : Type) [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] (G : Type) [Group G] [Finite G]
    (φ : G →* E) (m : ℕ) (a : Fin m → ℂ) (g : Fin m → G) (R : ℝ), StrictMono (fun i : Fin m => (a i).re) → 0 < R →
    (∀ i : Fin m, ‖a i‖ < R) →
    ∃ (Ps : ℂ → E) (k : ℕ) (C : ℝ), ∀ u : ℂ, R < ‖u‖ →
      SecAt (φ (jmp a g u)) Ps u ∧ IsUnit (Ps u) ∧ ‖Ps u‖ ≤ C * (1 + ‖u‖) ^ k
def Sol_Cut : Prop := ∀ (E : Type) [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] (G : Type) [Group G] [Finite G]
    (φ : G →* E) (m : ℕ) (a : Fin m → ℂ) (g : Fin m → G), StrictMono (fun i : Fin m => (a i).re) →
    ∃ (Ph : ℂ → E) (k : ℕ) (C : ℝ),
      (∀ u : ℂ, u ∉ Set.range a → SecAt (φ (jmp a g u)) Ph u ∧ ‖Ph u‖ ≤ C * (1 + ‖u‖) ^ k) ∧
      ∃ u : ℂ, u ∉ Set.range a ∧ IsUnit (Ph u)

def Row {G : Type} [Group G] {m : ℕ} (a : Fin m → ℂ) (g : Fin m → G) (f : ℂ → G → ℂ) : Prop :=
  (∀ u0 : ℂ, u0 ∉ Set.range a → ∀ x : G,
    AnalyticAt ℂ (fun u : ℂ => if u.re ≤ u0.re then f u x else f u (jmp a g u0 * x)) u0) ∧
  ∃ (k : ℕ) (C : ℝ), ∀ u : ℂ, u ∉ Set.range a → ∀ x : G, ‖f u x‖ ≤ C * (1 + ‖u‖) ^ k
def Dom_Cut : Prop := ∀ (G : Type) [Group G] [Finite G] (m : ℕ) (a : Fin m → ℂ) (g : Fin m → G) (f f' : ℂ → G → ℂ),
    StrictMono (fun i : Fin m => (a i).re) → Subgroup.closure (Set.range g) = ⊤ → Row a g f → Row a g f' →
    (∀ u : ℂ, u ∉ Set.range a → ∀ x : G, f u x * f' u x = 0) →
    (∀ u : ℂ, u ∉ Set.range a → ∀ x : G, f u x = 0) ∨ (∀ u : ℂ, u ∉ Set.range a → ∀ x : G, f' u x = 0)
def Inv_Cut : Prop := ∀ (G : Type) [Group G] (m : ℕ) (a : Fin m → ℂ) (g : Fin m → G) (f : ℂ → G → ℂ),
    Row a g f → (∀ u : ℂ, u ∉ Set.range a → ∀ x y : G, f u x = f u y) →
    ∃ r : ℂ[X], ∀ u : ℂ, u ∉ Set.range a → ∀ x : G, f u x = r.eval u
def Div_Cut : Prop := ∀ (G : Type) [Group G] [Finite G] (m : ℕ) (a : Fin m → ℂ) (g : Fin m → G) (f : ℂ → G → ℂ) (c : ℂ),
    Row a g f → c ∉ Set.range a → (∀ x : G, f c x = 0) →
    ∃ f1 : ℂ → G → ℂ, Row a g f1 ∧ ∀ u : ℂ, u ∉ Set.range a → ∀ x : G, f u x = (u - c) * f1 u x
def Sep_Cut : Prop := ∀ (G : Type) [Group G] [Finite G] (m : ℕ) (a : Fin m → ℂ) (g : Fin m → G) (δ : G),
    StrictMono (fun i : Fin m => (a i).re) → δ ≠ 1 →
    ∃ (f : ℂ → G → ℂ) (u : ℂ) (x : G), Row a g f ∧ u ∉ Set.range a ∧ f u (x * δ) ≠ f u x

structure Good {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G] (ρ : G →* (R ≃ₐ[ℂ] R)) (x : R)
    (D : Set ℂ) : Prop where
  dom : IsDomain R
  inj : Function.Injective ρ
  fix : ∀ δ : G, ρ δ x = x
  tr : ∀ r : ℂ[X], aeval x r = 0 → r = 0
  inv : ∀ f : R, (∀ δ : G, ρ δ f = f) → ∃ r : ℂ[X], f = aeval x r
  rad : ∀ c : ℂ, c ∉ D → (Ideal.span {x - algebraMap ℂ R c}).IsRadical
def HasRing (G : Type) [Group G] (D : Set ℂ) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R) (ρ : G →* (R ≃ₐ[ℂ] R)) (x : R), Good ρ x D
def Ring_Cut : Prop := ∀ (G : Type) [Group G] [Finite G] (m : ℕ) (a : Fin m → ℂ) (g : Fin m → G),
    StrictMono (fun i : Fin m => (a i).re) → Subgroup.closure (Set.range g) = ⊤ → HasRing G (Set.range a)
def Rot_Cut : Prop := ∀ (G : Type) [Group G] [Finite G] (m : ℕ) (a : Fin m → ℂ) (g : Fin m → G),
    Function.Injective a → Subgroup.closure (Set.range g) = ⊤ → HasRing G (Set.range a)
def Free_Cut : Prop := ∀ (R : Type) [CommRing R] [Algebra ℂ R] (G : Type) [Group G] [Finite G] (ρ : G →* (R ≃ₐ[ℂ] R))
    (x : R) (D : Set ℂ) (c : ℂ) (p : Ideal R) (δ : G), Good ρ x D → c ∉ D → p.IsPrime → x - algebraMap ℂ R c ∈ p →
    (∀ f : R, f ∈ p ↔ ρ δ f ∈ p) → δ = 1

end
end AbsoluteGrothendieck.RiemannExistenceFunctionRing
