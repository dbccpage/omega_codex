import Mathlib

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators
open Polynomial
noncomputable section

section Abs
variable {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G]
def ev (x f : R) (q : ℂ[X][X]) : R := q.eval₂ (aeval x : ℂ[X] →ₐ[ℂ] R).toRingHom f
def Rel (ρ : G →* (R ≃ₐ[ℂ] R)) (g : G) (P Q : R →ₐ[ℂ] ℂ) : Prop := ∀ f : R, Q f = P (ρ g f)
def Sec (x : R) (B : Set ℂ) (s : ℂ → (R →ₐ[ℂ] ℂ)) : Prop :=
  (∀ u ∈ B, s u x = u) ∧ ∀ f : R, DifferentiableOn ℂ (fun u : ℂ => s u f) B
def IsHolomorphicSectionModSubgroup (ρ : G →* (R ≃ₐ[ℂ] R)) (x : R) (H : Subgroup G) (W : Set ℂ) (s : ℂ → (R →ₐ[ℂ] ℂ)) : Prop :=
  (∀ u ∈ W, s u x = u) ∧ ∀ u0 ∈ W, ∃ (ε : ℝ) (t : ℂ → (R →ₐ[ℂ] ℂ)), 0 < ε ∧ Sec x (Metric.ball u0 ε) t ∧
    ∀ u ∈ W, u ∈ Metric.ball u0 ε → ∃ h ∈ H, Rel ρ h (t u) (s u)
def Loop (ρ : G →* (R ≃ₐ[ℂ] R)) (x : R) (d : ℂ) (g : G) : Prop :=
  ∃ (ε : ℝ) (sL sT sR sB : ℂ → (R →ₐ[ℂ] ℂ)), 0 < ε ∧
    Sec x (Metric.ball d ε ∩ {u : ℂ | u.re < d.re}) sL ∧ Sec x (Metric.ball d ε ∩ {u : ℂ | d.im < u.im}) sT ∧
    Sec x (Metric.ball d ε ∩ {u : ℂ | d.re < u.re}) sR ∧ Sec x (Metric.ball d ε ∩ {u : ℂ | u.im < d.im}) sB ∧
    ∀ u ∈ Metric.ball d ε, (u.re < d.re → d.im < u.im → sL u = sT u) ∧ (d.re < u.re → d.im < u.im → sT u = sR u) ∧
      (u.re < d.re → u.im < d.im → sL u = sB u) ∧ (d.re < u.re → u.im < d.im → Rel ρ g (sR u) (sB u))
structure Setup (ρ : G →* (R ≃ₐ[ℂ] R)) (x : R) (D : Finset ℂ) : Prop where
  fix : ∀ g : G, ρ g x = x
  int : ∀ f : R, ∃ q : ℂ[X][X], q.Monic ∧ ev x f q = 0
  ex : ∀ u : ℂ, u ∉ D → ∃ P : R →ₐ[ℂ] ℂ, P x = u
  trans : ∀ P Q : R →ₐ[ℂ] ℂ, P x = Q x → P x ∉ D → ∃! g : G, Rel ρ g P Q
  loc : ∀ P : R →ₐ[ℂ] ℂ, P x ∉ D →
    ∃ (ε : ℝ) (s : ℂ → (R →ₐ[ℂ] ℂ)), 0 < ε ∧ Sec x (Metric.ball (P x) ε) s ∧ s (P x) = P
  red : ∀ f : R, {u : ℂ | ∃ P : R →ₐ[ℂ] ℂ, P x = u ∧ P f = 0}.Infinite → f = 0
structure Prim [Fintype G] (ρ : G →* (R ≃ₐ[ℂ] R)) (x y : R) (F : ℂ[X][X]) (Δ : ℂ[X]) : Prop where
  dom : IsDomain R
  fix : ∀ g : G, ρ g x = x
  int : ∀ f : R, ∃ q : ℂ[X][X], q.Monic ∧ ev x f q = 0
  mon : F.Monic
  prod : F.map (aeval x : ℂ[X] →ₐ[ℂ] R).toRingHom = ∏ g : G, (X - C (ρ g y))
  ker : ∀ q : ℂ[X][X], ev x y q = 0 → F ∣ q
  ne : Δ ≠ 0
  den : ∀ f : R, ∃ q : ℂ[X][X], aeval x Δ * f = ev x y q
  sep : ∀ u : ℂ, Δ.eval u ≠ 0 → (F.map (evalRingHom u)).Separable
end Abs

def PrimitiveElementGivesCovering : Prop := ∀ (R : Type) [CommRing R] [Algebra ℂ R] (G : Type) [Group G] [Fintype G]
    (ρ : G →* (R ≃ₐ[ℂ] R)) (x y : R) (F : ℂ[X][X]) (Δ : ℂ[X]) (D : Finset ℂ), Prim ρ x y F Δ →
    (∀ u : ℂ, Δ.eval u = 0 → u ∈ D) → Setup ρ x D
def Uniq_Cut : Prop := ∀ (R : Type) [CommRing R] [Algebra ℂ R] (G : Type) [Group G] [Fintype G]
    (ρ : G →* (R ≃ₐ[ℂ] R)) (x : R) (D : Finset ℂ), Setup ρ x D →
    ∀ (B : Set ℂ) (s s' : ℂ → (R →ₐ[ℂ] ℂ)) (u0 : ℂ), IsPreconnected B → (∀ u ∈ B, u ∉ D) → Sec x B s → Sec x B s' →
      u0 ∈ B → s u0 = s' u0 → ∀ u ∈ B, s u = s' u
def Conv_Cut : Prop := ∀ (R : Type) [CommRing R] [Algebra ℂ R] (G : Type) [Group G] [Fintype G]
    (ρ : G →* (R ≃ₐ[ℂ] R)) (x : R) (D : Finset ℂ), Setup ρ x D →
    ∀ (B : Set ℂ) (P : R →ₐ[ℂ] ℂ), IsOpen B → Convex ℝ B → (∀ u ∈ B, u ∉ D) → P x ∈ B →
      ∃ s : ℂ → (R →ₐ[ℂ] ℂ), Sec x B s ∧ s (P x) = P
def Glue_Cut : Prop := ∀ (R : Type) [CommRing R] [Algebra ℂ R] (G : Type) [Group G] [Fintype G]
    (ρ : G →* (R ≃ₐ[ℂ] R)) (x : R) (D : Finset ℂ), Setup ρ x D → (∀ d ∈ D, ∀ d' ∈ D, d.re = d'.re → d = d') →
    ∃ (g : ℂ → G) (s : ℂ → (R →ₐ[ℂ] ℂ)), (∀ d ∈ D, Loop ρ x d (g d)) ∧
      IsHolomorphicSectionModSubgroup ρ x (Subgroup.closure (g '' (D : Set ℂ))) (D : Set ℂ)ᶜ s
def Sym_Cut : Prop := ∀ (R : Type) [CommRing R] [Algebra ℂ R] (G : Type) [Group G] [Fintype G]
    (ρ : G →* (R ≃ₐ[ℂ] R)) (x : R) (D : Finset ℂ), Setup ρ x D →
    ∀ (H : Subgroup G) (s : ℂ → (R →ₐ[ℂ] ℂ)), IsHolomorphicSectionModSubgroup ρ x H (D : Set ℂ)ᶜ s → H = ⊤
def Ine_Cut : Prop := ∀ (R : Type) [CommRing R] [Algebra ℂ R] (G : Type) [Group G]
    (ρ : G →* (R ≃ₐ[ℂ] R)) (x : R) (d : ℂ) (g : G), (∀ f : R, ∃ q : ℂ[X][X], q.Monic ∧ ev x f q = 0) →
    Loop ρ x d g → ∃ P : R →ₐ[ℂ] ℂ, P x = d ∧ Rel ρ g P P
def Abs_Cut : Prop := ∀ (R : Type) [CommRing R] [Algebra ℂ R] (G : Type) [Group G] [Fintype G]
    (ρ : G →* (R ≃ₐ[ℂ] R)) (x : R) (D : Finset ℂ), Setup ρ x D →
    ∃ g : ℂ → G, (∀ d ∈ D, ∃ P : R →ₐ[ℂ] ℂ, P x = d ∧ Rel ρ (g d) P P) ∧ Subgroup.closure (g '' (D : Set ℂ)) = ⊤

def Sch_Cut : Prop := ∀ (G : Type) [Group G] [Finite G] (V : Subgroup G) (ι κ : Type) [Fintype ι] [Fintype κ]
    (g : ι → G) (Q : Type) [Group Q] (φ : V →* Q) (i : κ → ι) (w : κ → G) (n : ℕ),
    Subgroup.closure (Set.range g) = ⊤ → Function.Surjective φ →
    (∀ (j j' : κ) (e : ℕ), i j = i j' → (w j')⁻¹ * g (i j) ^ e * w j ∈ V → j = j') →
    (∀ (j : κ) (e : ℕ) (h : (w j)⁻¹ * g (i j) ^ e * w j ∈ V), φ ⟨_, h⟩ = 1) →
    V.index * Fintype.card ι + 1 ≤ n + Fintype.card κ + V.index →
    ∃ y : Fin n → Q, Subgroup.closure (Set.range y) = ⊤
def Lim_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (d : ℕ),
    (∀ (Q : Type) [Group Q] [Finite Q] (φ : F →* Q), IsLocallyConstant φ → Function.Surjective φ →
      ∃ y : Fin d → Q, Subgroup.closure (Set.range y) = ⊤) →
    ∃ y : Fin d → F, (Subgroup.closure (Set.range y)).topologicalClosure = ⊤

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators
