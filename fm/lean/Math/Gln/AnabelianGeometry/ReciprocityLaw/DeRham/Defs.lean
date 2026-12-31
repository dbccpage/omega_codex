import Gln.AnabelianGeometry.ReciprocityLaw.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open Filter Topology Matrix

variable (p : ℕ) [Fact p.Prime]

abbrev LocalGroup := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p

abbrev LocalRep (N : ℕ) := LocalGroup p → Matrix (Fin N) (Fin N) ℚ_[p]

variable {p} {N : ℕ}

theorem isometry_localGroup (g : LocalGroup p) : Isometry g :=
  AddMonoidHomClass.isometry_of_norm g fun x => (spectralNorm_eq_of_equiv g x).symm

def act (g : LocalGroup p) : ℂ_[p] →+* ℂ_[p] :=
  UniformSpace.Completion.mapRingHom (g : PadicAlgCl p →+* PadicAlgCl p)
    (isometry_localGroup g).continuous

def cyclotomic (g : LocalGroup p) : ℚ_[p] :=
  ((cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv : ℤ_[p]) : ℚ_[p])

structure IsRep (G : OpenSubgroup (LocalGroup p)) (τ : LocalRep p N) : Prop where
  map_one : τ 1 = 1
  map_mul : ∀ g ∈ G, ∀ h ∈ G, τ (g * h) = τ g * τ h
  continuousOn : ContinuousOn τ G

def action (τ : LocalRep p N) (g : LocalGroup p) (x : Fin N → ℂ_[p]) : Fin N → ℂ_[p] :=
  fun i => ∑ j, τ g i j • act g (x j)

def weightPart (τ : LocalRep p N) (w : ℕ) : Submodule ℂ_[p] (Fin N → ℂ_[p]) :=
  Submodule.span ℂ_[p] {x | ∀ᶠ g in 𝓝 1, action τ g x = cyclotomic g ^ w • x}

def IsHodgeTate (τ : LocalRep p N) : Prop := weightPart τ 0 ⊔ weightPart τ 1 = ⊤

def HasFiltration (Q : ∀ n, LocalRep p n → Prop) (τ : LocalRep p N) : Prop :=
  ∃ (V₁ : Submodule ℚ_[p] (Fin N → ℚ_[p])) (r : ℕ) (n : Fin r → ℕ) (τ' : ∀ i, LocalRep p (n i))
    (q : ∀ i, Matrix (Fin (n i)) (Fin N) ℚ_[p]), (∀ i, Q _ (τ' i)) ∧
    (∀ y : ∀ i, Fin (n i) → ℚ_[p], ∃ x ∈ V₁, ∀ i, q i *ᵥ x = y i) ∧ ∀ᶠ g in 𝓝 1,
      (∀ x, τ g *ᵥ x - x ∈ V₁) ∧ (∀ i, ∀ x ∈ V₁, q i *ᵥ (τ g *ᵥ x) = τ' i g *ᵥ (q i *ᵥ x)) ∧
      ∀ x ∈ V₁, (∀ i, q i *ᵥ x = 0) → τ g *ᵥ x = cyclotomic g • x

open Classical in
def localRep {L : Type} [Field L] (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p])
    (e : AlgebraicClosure L →+* PadicAlgCl p) : LocalRep p N := fun g =>
  if h : ∃ σ : GaloisGroup L, ∀ x, e (σ x) = g (e x) then (ρ h.choose).val else 1

variable (p) in
structure DeRhamRing where
  B : Type
  F : Type
  [commRing : CommRing B]
  [algebra : Algebra ℚ_[p] B]
  [field : Field F]
  [algebraField : Algebra ℚ_[p] F]
  gal : LocalGroup p →* (B ≃ₐ[ℚ_[p]] B)
  galField : LocalGroup p →* (F ≃ₐ[ℚ_[p]] F)
  θ : B →ₐ[ℚ_[p]] ℂ_[p]
  t : B
  incl : B →ₐ[ℚ_[p]] F
  incl_injective : Function.Injective incl
  incl_gal : ∀ g b, incl (gal g b) = galField g (incl b)
  exists_incl : ∀ x : F, ∃ (n : ℕ) (b : B), incl t ^ n * x = incl b
  θ_gal : ∀ g b, θ (gal g b) = act g (θ b)
  θ_eq_zero : ∀ b, θ b = 0 ↔ t ∣ b
  gal_t : ∀ g, gal g t = cyclotomic g • t
  complete : IsAdicComplete (Ideal.span {t}) B
  norm : ℕ → Seminorm ℚ_[p] B
  norm_gal : ∀ n g b, norm n (gal g b) = norm n b
  tendsto_gal : ∀ n b, Tendsto (fun g => norm n (gal g b - b)) (𝓝 1) (𝓝 0)
  θ_bounded : ∀ n, ∃ c : ℝ, 0 < c ∧ ∀ b, ‖θ b‖ ≤ c * norm n b
  exists_lift : ∀ n, ∃ c : ℝ, 0 < c ∧ ∀ z, ∃ b, θ b = z ∧ norm n b ≤ c * ‖z‖
  norm_graded : ∀ n, ∃ c : ℝ, 0 < c ∧ ∀ b,
    ‖θ b‖ ≤ c * norm n (t ^ n * b) ∧ norm n (t ^ n * b) ≤ c * ‖θ b‖

namespace DeRhamRing
attribute [instance] commRing algebra field algebraField
variable (P : DeRhamRing p) (τ : LocalRep p N)

def action (g : LocalGroup p) (x : Fin N → P.B) : Fin N → P.B :=
  fun i => ∑ j, τ g i j • P.gal g (x j)

def IsDeRham : Prop :=
  Submodule.span P.B {x | ∃ w ≤ 1, ∀ᶠ g in 𝓝 1, P.action τ g x = cyclotomic g ^ (w : ℕ) • x} = ⊤

end DeRhamRing

variable (p)

structure AxSenTate : Prop where
  invariants : ∀ (G : OpenSubgroup (LocalGroup p)) (z : ℂ_[p]), (∀ g ∈ G, act g z = z) →
    ∃ x : PadicAlgCl p, z = x
  twisted : ∀ (G : OpenSubgroup (LocalGroup p)) (j : ℤ) (z : ℂ_[p]), j ≠ 0 →
    (∀ g ∈ G, cyclotomic g ^ j • act g z = z) → z = 0
  cocycle : ∀ (G : OpenSubgroup (LocalGroup p)) (j : ℤ) (c : LocalGroup p → ℂ_[p]), j ≠ 0 →
    ContinuousOn c G → (∀ g ∈ G, ∀ h ∈ G, c (g * h) = c g + cyclotomic g ^ j • act g (c h)) →
    ∃ z, ∀ g ∈ G, c g = cyclotomic g ^ j • act g z - z
  closedRange : ∀ (G : OpenSubgroup (LocalGroup p)) (j : ℤ), ∃ c : ℝ, 0 < c ∧ ∀ (z : ℂ_[p]) (ε : ℝ),
    (∀ g ∈ G, ‖cyclotomic g ^ j • act g z - z‖ ≤ ε) →
    ∃ y, (∀ g ∈ G, cyclotomic g ^ j • act g y = y) ∧ ‖z - y‖ ≤ c * ε

def WeightDescent : Prop :=
  ∀ (N : ℕ) (G : OpenSubgroup (LocalGroup p)) (τ : LocalRep p N) (w : ℕ), IsRep G τ →
    weightPart τ w = Submodule.span ℂ_[p] {x | ∀ g ∈ G, action τ g x = cyclotomic g ^ w • x}

variable {p} (P : DeRhamRing p)

structure Lifting : Prop where
  lift : ∀ (N : ℕ) (G : OpenSubgroup (LocalGroup p)) (τ : LocalRep p N) (w : ℕ) (x : Fin N → P.B),
    IsRep G τ → IsHodgeTate τ →
    (∀ g ∈ G, ∀ i, P.t ^ (w + 1) ∣ P.action τ g x i - cyclotomic g ^ w • x i) →
    ∃ y : Fin N → P.B, (∀ i, P.t ^ (w + 1) ∣ y i - x i) ∧
      ∀ g ∈ G, P.action τ g y = cyclotomic g ^ w • y
  criterion : ∀ (N : ℕ) (G : OpenSubgroup (LocalGroup p)) (τ : LocalRep p N), IsRep G τ →
    (P.IsDeRham τ ↔ IsHodgeTate τ ∧ ∀ z, (∀ g ∈ G, action τ g z = cyclotomic g • z) →
      ∃ x : Fin N → P.B, P.θ ∘ x = z ∧ ∀ g ∈ G, ∀ i, P.t ^ 2 ∣ P.action τ g x i - cyclotomic g • x i)
  basis : ∀ (N : ℕ) (G : OpenSubgroup (LocalGroup p)) (τ : LocalRep p N), IsRep G τ → P.IsDeRham τ →
    ∃ (b : Module.Basis (Fin N) P.B (Fin N → P.B)) (w : Fin N → ℕ),
      ∀ i, w i ≤ 1 ∧ ∀ g ∈ G, P.action τ g (b i) = cyclotomic g ^ w i • b i

def LimitIsDeRham : Prop :=
  ∀ (N : ℕ) (G : OpenSubgroup (LocalGroup p)) (τ : LocalRep p N), IsRep G τ → IsHodgeTate τ →
    (∀ ε : ℝ, 0 < ε → ∃ τ', IsRep G τ' ∧ P.IsDeRham τ' ∧ ∀ g ∈ G, ∀ i j, ‖τ' g i j - τ g i j‖ < ε) →
    P.IsDeRham τ

def FilteredIsDeRham : Prop :=
  ∀ (N : ℕ) (G : OpenSubgroup (LocalGroup p)) (τ : LocalRep p N), IsRep G τ → IsHodgeTate τ →
    HasFiltration (fun _ τ' => (∃ G', IsRep G' τ') ∧ (IsHodgeTate τ' → P.IsDeRham τ')) τ →
    P.IsDeRham τ

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
