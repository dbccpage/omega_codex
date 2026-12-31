import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Hodge
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.BoundaryField

open PadicHodge Filter
open scoped TensorProduct

namespace ArtinSoluble.P
noncomputable section
variable {p : ℕ} [Fact p.Prime] {f : ℕ}

variable (p f) in
structure Layer (σ : Type) [Fintype σ] where
  W : Type
  [finite : Finite W]
  G : W → Subgroup (Γ p)
  isExt : ∀ w, IsExt f (G w)
  w₀ : W
  π : W → Γ p → σ → ℤ_[p]
  isHom : ∀ w, IsHom (G w) (π w)
  span : ∀ l : W → Γ p → ℚ_[p], (∀ w, IsHom (G w) (l w)) →
    ∃ c : σ → ℚ_[p], ∀ w, ∀ g ∈ G w, ∑ i, c i * π w g i = l w g
  ℓ : σ → ℚ_[p]
  ℓ_eq : ∀ g ∈ G w₀, ∑ i, ℓ i * π w₀ g i = logEps g
  μ₀ : Γ p → (Qp p)ˣ
  isChar : IsChar (G w₀) μ₀
  a : W → Γ p → Qp p
  a_mul : ∀ w s, ∀ g ∈ G w, a w (s * g) = a w s

namespace Layer
attribute [instance] finite
variable {σ : Type} [Fintype σ] (L : Layer p f σ)
def H : Subgroup (Γ p) := L.G L.w₀
def μ (χ : Chars p σ) : Γ p → (Qp p)ˣ := L.μ₀ * along (L.π L.w₀) χ
def X (τ : ZMod f) : Set (Chars p σ) := {χ | ∀ w s, Over f s τ → wt (along (L.π w) χ) s = L.a w s}
def coset (J : Set (ZMod f)) (χ₀ : Chars p σ) : Set (Chars p σ) :=
  {χ | ∀ τ ∈ J, ∀ w s, Over f s τ → wt (along (L.π w) χ) s = wt (along (L.π w) χ₀) s}
end Layer

variable (p f) in
structure Seed (N : ℕ) where
  H : Subgroup (Γ p)
  isExt : IsExt f H
  ψ : Fin N → Γ p → (Qp p)ˣ
  isChar : ∀ i, IsChar H (ψ i)
  crys : ∀ i, IsCrys H (ofChar (ψ i))
  up : Finset (Fin N)
  up_ne : up.Nonempty
  kv : Fin N → ZMod f → ℤ
  k : ZMod f → ℤ
  top : Fin N → ZMod f
  S1 : ∀ i ∉ up, ∀ j ∈ up, ∀ s τ, Over f s τ → ∃ m : ℤ, m < kv j τ ∧ wt (ψ i) s = m
  S2_wt : ∀ i ∈ up, ∀ s τ, Over f s τ → wt (ψ i) s = kv i τ
  S2_max : ∀ τ, IsGreatest ((kv · τ) '' up) (k τ)
  S2_top : ∀ i ∈ up, kv i (top i) = k (top i)
  S3 : ∀ i j, AlwaysGeneric H (ofChar (ψ i / ψ j))

variable {N : ℕ}

namespace Seed
variable (D : Seed p f N)
def mat (g : Γ p) : Matrix (Fin N) (Fin N) (Qp p) := Matrix.diagonal fun i => D.ψ i g

def Fits {σ : Type} [Fintype σ] (L : Layer p f σ) : Prop :=
  L.H ≤ D.H ∧ ∀ s τ, Over f s τ → L.a L.w₀ s = -D.k τ - wt L.μ₀ s

def IsSpecial (i : Fin N) (τ : ZMod f) (μ : Γ p → (Qp p)ˣ) : Prop :=
  IsChar D.H μ ∧ HasBePeriod D.H (ofChar (D.ψ i * μ)) ∧ ∀ s ν, Over f s ν →
    wt (D.ψ i * μ) s = (D.k τ - D.kv i τ) * ((if ν = D.top i then 1 else 0) - if ν = τ then 1 else 0)
end Seed

def FinOrder (H : Subgroup (Γ p)) (μ : Γ p → (Qp p)ˣ) : Prop := ∃ n : ℕ, 0 < n ∧ ∀ g ∈ H, μ g ^ n = 1

def TorsFree (H : Subgroup (Γ p)) (μ : Γ p → (Qp p)ˣ) : Prop := ∀ g ∈ H, IsOfFinOrder (μ g) → μ g = 1

section Tests
variable {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] {A : Type} [CommRing A] [Algebra (Qp p) A]

def comp (φ : Module.Dual (Qp p) A) : A ⊗[Qp p] C →ₗ[Qp p] C :=
  (TensorProduct.lid (Qp p) C).toLinearMap ∘ₗ φ.rTensor C

structure Test (B : Boundary p C) (D : Seed p f N) (ρ : Γ p → Matrix (Fin N) (Fin N) A) where
  σ : Type
  [fintype : Fintype σ]
  L : Layer p f σ
  fits : D.Fits L
  τ₀ : ZMod f
  y : ZMod f → Chars p σ → (Γ p → Fin N → A) → A ⊗[Qp p] C
  linear : ∀ τ, ∀ χ ∈ L.X τ, ∀ c ∈ Z1 L.H (twist (ofMatrix ρ) (L.μ χ)),
    ∀ c' ∈ Z1 L.H (twist (ofMatrix ρ) (L.μ χ)), ∀ a : A, y τ χ (a • c + c') = a • y τ χ c + y τ χ c'
  cob : ∀ τ, ∀ χ ∈ L.X τ, ∀ c ∈ B1 L.H (twist (ofMatrix ρ) (L.μ χ)), y τ χ c = 0
  hol : ∀ c, IsFamily L.H (L.π L.w₀) (twist (ofMatrix ρ) L.μ₀) c → ∀ τ φ,
    HolOn (L.X τ) fun χ => comp φ (y τ χ (c χ))
  u : ZMod f → Chars p σ → ℕ → (A ⊗[Qp p] C)ˣ
  bv : ∀ c, IsFamily L.H (L.π L.w₀) (twist (ofMatrix ρ) L.μ₀) c → ∀ φ,
    ∃ a : MvPowerSeries σ B.F, Bdd a ∧ ∀ τ, ∀ χ ∈ L.X τ, B.Takes (ofType f τ₀ τ) (ev a χ) fun n =>
      comp φ ((u τ χ n).val * y τ (B.θ L.ℓ n * χ) (c (B.θ L.ℓ n * χ)))

attribute [instance] Test.fintype
variable {B : Boundary p C} {D : Seed p f N} {ρ : Γ p → Matrix (Fin N) (Fin N) A}

def values (𝒴 : Set (Test B D ρ)) (H' : Subgroup (Γ p)) (μ : Γ p → (Qp p)ˣ) (τ : ZMod f)
    (c : Γ p → Fin N → A) : Set (A ⊗[Qp p] C) :=
  {v | ∃ t ∈ 𝒴, t.L.H = H' ∧ ∃ χ ∈ t.L.X τ, Set.EqOn (t.L.μ χ) μ H' ∧ v = t.y τ χ c}

def IsNull (𝒴 : Set (Test B D ρ)) (H' : Subgroup (Γ p)) (μ : Γ p → (Qp p)ˣ) (τ : ZMod f)
    (c : Γ p → Fin N → A) : Prop := ∀ v ∈ values 𝒴 H' μ τ c, v = 0

structure Enough (r : A →ₐ[Qp p] Qp p) (𝒴 : Set (Test B D ρ)) : Prop where
  C1 : ∀ t ∈ 𝒴, ∃ τ, ∃ χ₀ ∈ t.L.X τ, ∀ ξ, IsOfFinOrder ξ →
    ∀ c ∈ Z1 t.L.H (twist (ofMatrix ρ) (t.L.μ (χ₀ * ξ))), (∀ g ∈ t.L.H, ∀ i ∈ D.up, r (c g i) = 0) →
      KerExpStar t.L.H (twist (ofMatrix D.mat) (t.L.μ (χ₀ * ξ))) (idem p f τ) (fun g i => r (c g i)) →
        comp r.toLinearMap (t.y τ (χ₀ * ξ) c) = 0
  C2 : ∀ i ∈ D.up, ∀ τ μ, D.IsSpecial i τ μ → ∀ c ∈ Z1 D.H (twist (ofMatrix ρ) μ),
    (∀ v ∈ values 𝒴 D.H μ τ c, comp r.toLinearMap v = 0) →
      KerExpStar D.H (twist (ofMatrix D.mat) μ) (idem p f τ) fun g i => r (c g i)
  C3 : ∀ i ∈ D.up, ∀ H' ≤ D.H, IsOpen (H' : Set (Γ p)) → ∀ μ, IsChar H' μ → FinOrder H' (D.ψ i * μ) →
    ∀ c ∈ Z1 H' (twist (ofMatrix ρ) μ),
      (∀ H'' ≤ H', IsOpen (H'' : Set (Γ p)) → Set.EqOn (D.ψ i * μ) 1 H'' → IsNull 𝒴 H'' μ (D.top i) c) →
        IsNull 𝒴 H' μ (D.top i) c

end Tests

variable (p)

def P8_2 : Prop :=
  7 ≤ p → ∀ f N, 3 ≤ f → ∀ D : Seed p f N, ∀ i ∈ D.up,
    D.IsSpecial i (D.top i) (D.ψ i)⁻¹ ∧ (∀ τ, ∃ μ, D.IsSpecial i τ μ) ∧
    (∀ τ μ, D.IsSpecial i τ μ → ∀ H' ≤ D.H, ∀ ξ, IsChar H' ξ → FinOrder H' ξ →
      AlwaysGeneric H' (twist (ofMatrix D.mat) (μ * ξ))) ∧
    ∀ (σ : Type) [Fintype σ] (L : Layer p f σ), D.Fits L → TorsFree L.H L.μ₀ → TorsFree L.H (D.ψ i) →
      (∀ g ∈ L.H, ∀ x : Qp p, x ^ (p ^ f - 1) = -p → g x = x) →
      (∀ τ μ, D.IsSpecial i τ μ → ∃ χ ∈ L.X τ, Set.EqOn (L.μ χ) μ L.H) ∧
      ∀ χ, FinOrder L.H (D.ψ i * L.μ χ) → ∃ m, ∀ g ∈ L.H, (D.ψ i * L.μ χ) g ^ p ^ m = 1

def P8_3 : Prop :=
  7 ≤ p → ∀ f N, 3 ≤ f → ∀ (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C)
    (D : Seed p f N) (A : Type) [CommRing A] [Algebra (Qp p) A] [IsLocalRing A] [Module.Finite (Qp p) A]
    (r : A →ₐ[Qp p] Qp p) (ρ : Γ p → Matrix (Fin N) (Fin N) A),
    IsRep D.H (ofMatrix ρ) → (∀ g ∈ D.H, (ρ g).map r = D.mat g) →
    (∀ (I : Ideal A) (r' : A ⧸ I →ₐ[Qp p] Qp p),
      ∃ 𝒴 : Set (Test B D fun g => (ρ g).map (Ideal.Quotient.mk I)), Enough r' 𝒴) →
    (D.up = .univ ∨ D.upᶜ.card = 1 ∧ ∀ᶠ g in nhds (1 : Γ p),
      (∀ x : Qp p, ‖x‖ ≤ 1 → ‖g x - x‖ < 1) → (ρ g).det = algebraMap _ A (D.mat g).det) →
    IsCrys D.H (ofMatrix ρ)

def P9_2 : Prop :=
  ∀ f, 0 < f → ∀ (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] [CompleteSpace C]
    (σ : Type) [Fintype σ] (L : Layer p f σ) (J : Set (ZMod f)), J ≠ .univ → ∀ χ₀ (y : Chars p σ → C),
    HolOn (L.coset J χ₀) y → (∀ χ ∈ L.coset J χ₀, ∃ θ, IsOfFinOrder θ ∧ y (θ * χ) = 0) →
      ∀ χ ∈ L.coset J χ₀, y χ = 0

variable {p} in
structure IsGraded {U : Type} [AddCommGroup U] [Module (Qp p) U] {r : ℕ} (H : Subgroup (Γ p))
    (ρ : Γ p → Module.End (Qp p) U) (n : ℕ) (κ : (Γ p → U) →ₗ[Qp p] ZMod f → Fin r → Qp p) : Prop where
  surj : ∀ v, ∃ c ∈ Z1 H ρ, κ c = v
  ker : ∀ c ∈ Z1 H ρ, κ c = 0 ↔ c ∈ B1 H ρ
  exp : ∀ c ∈ Z1 H ρ, ∀ ν, ImExp H ρ (idem p f (ν + n)) c → ∀ ν' ≠ ν, κ c ν' = 0
  expStar : ∀ c ∈ Z1 H ρ, ∀ ν, κ c ν = 0 → KerExpStar H ρ (idem p f (ν + n)) c

def PadicPeriodTheorem : Prop :=
  7 ≤ p → ∀ f, 0 < f → ∀ (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C)
    (H : Subgroup (Γ p)) (σ : Type) [Fintype σ] (π : Γ p → σ → ℤ_[p]) (ℓ : σ → ℚ_[p])
    (U : Type) [AddCommGroup U] [Module (Qp p) U] [Module.Finite (Qp p) U] (ρ : Γ p → Module.End (Qp p) U)
    (r : ℕ), IsExt f H → IsHom H π → (∀ g ∈ H, ∑ i, ℓ i * π g i = logEps g) → IsRep H ρ →
    f * r = H.index * Module.finrank (Qp p) U →
    ∃ h : (Chars p σ → Γ p → U) → ZMod f → Fin r → MvPowerSeries σ B.F, (∀ c ν i, Bdd (h c ν i)) ∧
      ∀ χ, ∃ (g : ZMod f → GL (Fin r) B.F) (κ : ℕ → (Γ p → U) →ₗ[Qp p] ZMod f → Fin r → Qp p),
        (∀ᶠ n in atTop, IsGraded H (twist ρ (along π (B.θ ℓ n * χ))) n (κ n)) ∧
        ∀ c, IsFamily H π ρ c → ∀ ν i, B.Takes atTop (∑ j, g ν i j * ev (h c ν j) χ) fun n =>
          algebraMap _ C (κ n (c (B.θ ℓ n * χ)) ν i)

end
end ArtinSoluble.P
