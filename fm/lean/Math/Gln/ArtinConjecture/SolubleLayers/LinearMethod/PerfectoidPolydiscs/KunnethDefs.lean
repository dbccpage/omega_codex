import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Cochains
noncomputable section
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S ι : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]

structure IsPerfPoly (f : R →ₐ[ℂ_[p]] S) (t : ι → AddChar (PInvertedNaturals p) S) (s : Set ι) (Z' : Set (Pt p S)) (Z : Set (Pt p R)) : Prop where
  base : IsSpace Z
  image : Pt.comap f '' Z' = Z
  lt : ∀ y ∈ Z', ∀ i ∈ s, y (t i 1) < 1
  compact : ∀ V ⊆ Z, IsCompact V → ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, IsCompact {y ∈ above f Z' V | ∀ i ∈ s, y (t i 1) ≤ ρ}
  dense : ∀ B : Subalgebra ℂ_[p] S, (∀ a, f a ∈ B) → (∀ i ∈ s, ∀ a, t i a ∈ B) →
    ∀ y ∈ Z', ∀ y' ∈ Z', ∀ a, ∀ ε > 0, ∃ b ∈ B, y (a - b) < ε ∧ y' (a - b) < ε
  full : ∀ (Ω : Geo p) (ψ : S →ₐ[ℂ_[p]] Ω) (τ : ι → AddChar (PInvertedNaturals p) Ω), .of ψ ∈ Z' → (∀ i, ‖τ i 1‖ < 1) →
    ∃ ψ' : S →ₐ[ℂ_[p]] Ω, .of ψ' ∈ Z' ∧ ψ'.comp f = ψ.comp f ∧ ∀ i ∈ s, ∀ a, ψ' (t i a) = τ i a

structure IsPerfDisc (f : R →ₐ[ℂ_[p]] S) (t : AddChar (PInvertedNaturals p) S) (Z' : Set (Pt p S)) (Z : Set (Pt p R)) : Prop where
  base : IsSpace Z
  image : Pt.comap f '' Z' = Z
  lt : ∀ y ∈ Z', y (t 1) < 1
  compact : ∀ V ⊆ Z, IsCompact V → ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, IsCompact {y ∈ above f Z' V | y (t 1) ≤ ρ}
  dense : ∀ B : Subalgebra ℂ_[p] S, (∀ a, f a ∈ B) → (∀ a, t a ∈ B) → ∀ y ∈ Z', ∀ y' ∈ Z', ∀ a, ∀ ε > 0, ∃ b ∈ B, y (a - b) < ε ∧ y' (a - b) < ε
  full : ∀ y ∈ Z', ∃ (Ω : Geo p) (ψ : S →ₐ[ℂ_[p]] Ω), .of ψ = y ∧ ∀ τ : AddChar (PInvertedNaturals p) Ω, ‖τ 1‖ < 1 →
    ∃ ψ' : S →ₐ[ℂ_[p]] Ω, .of ψ' ∈ Z' ∧ ψ'.comp f = ψ.comp f ∧ ∀ a, ψ' (t a) = τ a

namespace PerfectoidKunneth
open Classical in
variable (p) in
def ex (a : ℚ) : PInvertedNaturals p := if h : a ∈ PInvertedNaturals p then ⟨a, h⟩ else 0

variable (p) in
def exps (ρ : ℝ) : Set ℚ := {a | a ∈ PInvertedNaturals p ∨ 0 < ρ ∧ -a ∈ PInvertedNaturals p}

variable (t : AddChar (PInvertedNaturals p) S)

def ann (Z' : Set (Pt p S)) (ρ ρ' : ℝ) : Set (Pt p S) := Z' ∩ {y | y (t 1) ∈ Set.Icc ρ ρ'}

def mono (ε : ℝ) (a : ℚ) : AlexanderSpanierDeRhamCochain p S := if 0 ≤ a then AlexanderSpanierDeRhamCochain.var (t (ex p a)) else AlexanderSpanierDeRhamCochain.inv (ε ^ (-a : ℝ) / 2) (t (ex p (-a)))

def sum (f : R →ₐ[ℂ_[p]] S) (ε : ℝ) : (ℚ →₀ AlexanderSpanierDeRhamCochain p R) →ₗ[ℂ_[p]] AlexanderSpanierDeRhamCochain p S :=
  Finsupp.lsum ℂ_[p] fun a => LinearMap.mulLeft ℂ_[p] (mono t ε a) ∘ₗ (AlexanderSpanierDeRhamCochain.map f).toLinearMap

structure IsPol (Z : Set (Pt p R)) (k : ℤ) (r ρ : ℝ) (ω : ℚ →₀ AlexanderSpanierDeRhamCochain p R) : Prop where
  pos : 0 < ρ
  lt : ρ < 1
  neg : ∀ a ∈ ω.support, a < 0 ∧ -a ∈ PInvertedNaturals p
  closed : ∀ a : ℚ, (small (r / ρ ^ (a : ℝ))).Closed Z k (ω a)

structure IsBasis {α : Type} (Z : Set (Pt p R)) (k : ℤ) (e : α → AlexanderSpanierDeRhamCochain p R) : Prop where
  closed : ∀ r > 0, ∀ a, (small r).Closed Z k (e a)
  exact : ∀ r > 0, ∀ c : α →₀ ℂ_[p], (small r).Exact Z k (Finsupp.linearCombination _ e c) ↔ ∀ a, ‖c a‖ < r
  span : ∀ r > 0, ∀ ω, (small r).Closed Z k ω → ∃ c : α →₀ ℂ_[p], (small r).Exact Z k (ω - Finsupp.linearCombination _ e c)
end PerfectoidKunneth
end ArtinSoluble.L.BerkovichSpaces
