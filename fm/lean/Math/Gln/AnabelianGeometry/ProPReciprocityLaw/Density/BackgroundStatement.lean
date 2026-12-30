import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Density
open AnabelianReciprocityLaw
open scoped Matrix Kronecker

variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]

def IsCocycleBasis (ψ : P →* ℂ_[p]) {r : ℕ} (c : Fin r → P → ℂ_[p]) : Prop :=
  ∀ d : P → ℂ_[p], (Continuous d ∧ ∀ x y, d (x * y) = d x + ψ x * d y) ↔
    ∃! a : (Fin r → ℂ_[p]) × ℂ_[p], ∀ x, d x = ∑ i, a.1 i * c i x + a.2 * (ψ x - 1)

def IsCocycleMatrix (ψ : P →* ℂ_[p]) {r : ℕ} (c : Fin r → P → ℂ_[p]) (κ : MulAut P)
    (a : Matrix (Fin r) (Fin r) ℂ_[p]) : Prop :=
  ∀ j, ∃ b, ∀ x, c j (κ x) = ∑ i, a i j * c i x + b * (ψ x - 1)

def SpansAdjoint (ψ : P →* ℂ_[p]) (N : Set (MulAut P)) : Prop :=
  ∃ (r : ℕ) (c : Fin r → P → ℂ_[p]), IsCocycleBasis ψ c ∧
    (r ^ 2 - 1) ^ 2 + 1 ≤ Module.finrank ℂ_[p] (Submodule.span ℂ_[p]
      ((fun a => a ⊗ₖ a.adjugateᵀ) '' {a | ∃ κ ∈ N, IsCocycleMatrix ψ c κ a}))

section
variable {C : FieldCurve (PadicAlgCl p)} (h : C.geometric →* P)

structure IsUnramifiedQuotient : Prop where
  continuous : Continuous h
  surjective : Function.Surjective h
  eq_one_iff : ∀ s, h s = 1 ↔ ∀ N : OpenNormalSubgroup C.geometric, (∃ e, N.index = p ^ e) →
    (∀ V ∈ C.places, ∀ u : C.geometric, u.1 ∈ C.inertia V → u ∈ N) → s ∈ N

def InducesFixing (S : Set C.Ω) (σ : Gal(PadicAlgCl p/ℚ_[p])) (κ : MulAut P) : Prop :=
  ∃ s : C.Ω ≃+* C.Ω, (∀ x ∈ S, s x = x) ∧ (∀ c, s (algebraMap _ _ c) = algebraMap _ _ (σ c)) ∧
    ∀ u : C.geometric, ∃ v : C.geometric, (∀ x, v.1 (s x) = s (u.1 x)) ∧ h v = κ (h u)

def HasWeightOne (m : P → ℂ_[p]) : Prop :=
  Continuous m ∧ (∀ x y, m (x * y) = m x + m y) ∧ ∃ S : Set C.Ω, S.Finite ∧
    ∀ σ κ, InducesFixing h S σ κ → ∀ y, TwistsTo σ.toRingEquiv (m y) (m (κ y))

end

variable (p) in
def LocalDensity : Prop :=
  ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    (C : FieldCurve (PadicAlgCl p)) (h : C.geometric →* P) (S : Set C.Ω), S.Finite →
    IsUnramifiedQuotient h → ¬ IsHyperelliptic (PadicAlgCl p) C.F →
    (∃ l : Fin 12 → P → PadicAlgCl p, LinearIndependent (PadicAlgCl p) l ∧
      ∀ i, Continuous (l i) ∧ ∀ x y, l i (x * y) = l i x + l i y) →
    ∃ ψ : P →* ℂ_[p], IsLocallyConstant ψ ∧ ψ ≠ 1 ∧
      (∀ y, (∀ m, HasWeightOne h m → m y = 0) → ψ y = 1) ∧
      SpansAdjoint ψ {κ | (∃ σ, InducesFixing h S σ κ) ∧ ∀ y, FixesClass κ y}

end MainClauses.AnabelianReciprocity.ProP.Density
