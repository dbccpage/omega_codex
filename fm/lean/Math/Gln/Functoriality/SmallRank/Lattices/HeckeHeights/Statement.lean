import Mathlib

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Set

scoped instance (priority := low) infinite_of_free (O : Type) [CommRing O] [IsDomain O] [Module.Free ℤ O] :
    Infinite O := Module.Free.infinite ℤ O

section
variable {O : Type} [CommRing O] {V : Type} [AddCommGroup V] [Module O V]
  {𝔼 : Type} [NormedAddCommGroup 𝔼] [InnerProductSpace ℝ 𝔼]

open Classical in
noncomputable def deg (ι : V →+ 𝔼) (M : Submodule O V) : ℝ :=
  if h : ∃ b : (Σ r : ℕ, Fin r → V), LinearIndependent ℤ b.2 ∧
      (Submodule.span ℤ (range b.2) : Set V) = M then
    -(1 / 2) * Real.log (Matrix.gram ℝ (fun i => ι (h.choose.2 i))).det
  else 0

def degs (ι : V →+ 𝔼) (Λ : Submodule O V) (j : ℕ) : Set ℝ :=
  {x | ∃ E : Submodule O V, E ≤ Λ ∧ Module.finrank O E = j ∧ deg ι E = x}

noncomputable def hull (n : ℕ) (d : ℕ → ℝ) (j : ℕ) : ℝ :=
  sInf {x | ∃ c : ℕ → ℝ, (∀ k ≤ n, d k ≤ c k) ∧
    (∀ k, k + 2 ≤ n → c k + c (k + 2) ≤ 2 * c (k + 1)) ∧ c j = x}

noncomputable def Pol (ι : V →+ 𝔼) (n : ℕ) (Λ : Submodule O V) : ℕ → ℝ :=
  hull n (fun j => sSup (degs ι Λ j))

noncomputable def height (ι : V →+ 𝔼) (n : ℕ) (Λ : Submodule O V) : ℝ :=
  ∑ j ∈ Finset.Ioo 0 n, (Pol ι n Λ j - j * Pol ι n Λ n / n)

def IsMetric (ι : V →+ 𝔼) : Prop :=
  ∀ (r : ℕ) (b : Fin r → V), LinearIndependent ℤ b → LinearIndependent ℝ (fun i => ι (b i))

def heckeTerms (p : Ideal O) (q m : ℕ) (Λ' : Submodule O V) : Set (Submodule O V) :=
  {Λ'' | p • Λ' ≤ Λ'' ∧ Λ'' ≤ Λ' ∧ Λ''.toAddSubgroup.relIndex Λ'.toAddSubgroup = q ^ m}
end

def SlopeDropLatticeInequalities : Prop :=
  ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O]
    (K : Type) [Field K] [Algebra O K] [IsFractionRing O K]
    (V : Type) [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]
    (𝔼 : Type) [NormedAddCommGroup 𝔼] [InnerProductSpace ℝ 𝔼] (ι : V →+ 𝔼), IsMetric ι →
    ∀ (n : ℕ) (p : Ideal O), p.IsMaximal → p ≠ ⊥ →
    ∀ Λ : Submodule O V, Λ.FG → Module.finrank O Λ = n →
    (∀ j ≤ n, ∃ x, IsGreatest (degs ι Λ j) x) →
    let q := Ideal.absNorm p
    let l := Real.log q
    0 ≤ height ι n Λ ∧ Pol ι n Λ n = deg ι Λ ∧
    (2 * n ^ 3 * (n + 1) * l < height ι n Λ →
      ∃ (j : ℕ) (Λ' : Submodule O V), 0 < j ∧ j < n ∧ Λ'.FG ∧ Λ ∈ heckeTerms p q (n - j) Λ' ∧
        deg ι Λ' = deg ι Λ + (n - j) * l ∧ height ι n Λ' ≤ height ι n Λ - l / n ∧
        ∀ Λ'' ∈ heckeTerms p q (n - j) Λ', Λ'' ≠ Λ →
          deg ι Λ'' = deg ι Λ ∧ height ι n Λ'' ≤ height ι n Λ - l)

def HeckeHeightGrowth : Prop :=
  ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O]
    (K : Type) [Field K] [Algebra O K] [IsFractionRing O K]
    (V : Type) [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]
    (𝔼 : Type) [NormedAddCommGroup 𝔼] [InnerProductSpace ℝ 𝔼]
    (n : ℕ) (p : Ideal O), 0 < n → p.IsMaximal → p ≠ ⊥ →
    ∀ (Ω : Type) (ι : Ω → V →+ 𝔼) (adm : Ω → Set (Submodule O V)) (f : Ω → Submodule O V → ℂ)
      (lam : ℕ → ℂ), (∀ ω, IsMetric (ι ω)) →
    (∀ ω, ∀ Λ ∈ adm ω, Λ.FG ∧ Module.finrank O Λ = n ∧ ∀ j ≤ n, ∃ x, IsGreatest (degs (ι ω) Λ j) x) →
    (∀ ω (Λ Λ' : Submodule O V), Λ'.FG → p • Λ' ≤ Λ → Λ ≤ Λ' → (Λ ∈ adm ω ↔ Λ' ∈ adm ω)) →
    (∀ ω, ∀ Λ' ∈ adm ω, ∀ m ≤ n, lam m * f ω Λ' =
      ∑ᶠ Λ'' ∈ heckeTerms p (Ideal.absNorm p) m Λ', f ω Λ'') →
    (∀ H D : ℝ, ∃ B : ℝ, ∀ ω, ∀ Λ ∈ adm ω, height (ι ω) n Λ ≤ H → |deg (ι ω) Λ| ≤ D →
      ‖f ω Λ‖ ≤ B) →
    ∃ A B : ℝ, ∀ ω, ∀ Λ ∈ adm ω,
      ‖f ω Λ‖ ≤ B * Real.exp (A * (height (ι ω) n Λ + |deg (ι ω) Λ|))

end CellEstimates.ExpPolynomialsAndLatticeHeights
