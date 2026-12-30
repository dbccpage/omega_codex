import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.TransferDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AffineTrace.Main
noncomputable section
open scoped Classical TensorProduct Pointwise
open Matrix NumberField Function
namespace ArtinAllFields.Cx
open Ch
open Kron (IsTest IsDist Site kuhn)
variable (p : ℕ) [Fact p.Prime] {g : ℕ} {Q : Type} [AddCommGroup Q] [TopologicalSpace Q]

structure IsAdic (e : Q →+ Fin g → ℚ_[p]) : Prop where
  group : NonarchimedeanAddGroup Q
  t2 : T2Space Q
  compact : LocallyCompactSpace Q
  countable : SecondCountableTopology Q
  homeo : IsHomeomorph (p • · : Q → Q)
  quot : IsOpenQuotientMap e
  tame : ∀ L : OpenAddSubgroup Q, ∀ x, e x = 0 → ∃ n : ℕ, ¬ p ∣ n ∧ n • x ∈ L

variable {p}

def ActsOnOrientationBy (e : Q →+ Fin g → ℚ_[p]) (h : Q →+ Q) (u : ℤ_[p]) : Prop :=
  ∃ (A : Matrix (Fin g) (Fin g) ℚ_[p]) (L : AddSubgroup Q), (∀ x, e (h x) = A *ᵥ e x) ∧ IsTest .univ (L : Set Q) ∧
    u * A.det * L.relIndex (L.map h) = (L.map h).relIndex L

variable {H : Type} [Group H] [DistribMulAction H Q] [TopologicalSpace H]

variable (Q) in
def affSite (χ : H →* ℤ_[p]) : Site (Q × H) Q ℤ_[p] :=
  ⟨fun _ => True, .univ, fun _ => .univ, Set.range fun γ : Q × H => (fun v => (γ.1 + γ.2 • v.1, γ.2 * v.2), (γ.1 + γ.2 • ·), χ γ.2)⟩

variable (g) in
structure IsAffTrace (χ : H →* ℤ_[p]) (tr : List (Q × H) → Set Q → ℤ_[p]) : Prop where
  cocycle : (affSite Q χ).IsCocycle g tr
  cont : ∀ U, IsTest .univ U → Continuous fun v : Fin (g + 1) → Q × H => tr (.ofFn v) U
  unit : ∃ (t : Fin g → Q) (U : _), IsTest .univ U ∧ (∀ i, (t i + ·) '' U = U) ∧ kuhn (tr · U) (fun T => (∑ i ∈ T, t i, 1)) = 1

variable {e : Q →+ Fin g → ℚ_[p]}

section
variable {R W Δ I Y Y₀ : Type} [CommRing R] [AddCommGroup W] [Module R W] [Group Δ] [IsMulCommutative Δ] [TopologicalSpace Y₀]

variable (p) in
structure IsDense (τ : Δ → Q) : Prop where
  div : Bijective fun γ : Δ => γ ^ p
  mul : ∀ γ γ', τ (γ * γ') = τ γ + τ γ'
  dense : DenseRange τ

variable (R) in
def transSite (act : Δ → I → I) (τ : Δ → Q) : Site I Q R := ⟨fun _ => True, .univ, fun _ => .univ, Set.range fun γ => (act γ, (τ γ + ·), 1)⟩

def torus {M : Type} [AddCommGroup M] (act : Δ → I → I) (i : I) (t : Fin g → Δ) (c : List I → M) : M :=
  kuhn c fun T => act (T.toList.map t).prod i

variable (p) in
structure IsAffSys (Φ : Sys R Δ I (Y × Q → W)) (𝒮 : Submodule R (Y → W)) (Z : Set Y) (b : Y → Y₀) (τ : Δ → Y₀ → Q) : Prop where
  nil : IsNilpotent (p : R)
  valid : Φ.Valid
  ρ : ∀ γ h z, Φ.ρ γ h z = h (z.1, z.2 - τ γ (b z.1))
  sub : ∀ s, Φ.sub s = schwartzTensor Q 𝒮
  null : ∀ s, Φ.null s = vanish R W {z | z.1 ∈ Z}
  basis : TopologicalSpace.IsTopologicalBasis {U : Set Y₀ | IsClopen U}
  cut : ∀ f ∈ 𝒮, ∀ U, IsClopen U → (b ⁻¹' U).indicator f ∈ 𝒮
  compact : ∀ f ∈ 𝒮, ∃ C, IsCompact C ∧ support f ⊆ b ⁻¹' C
  cont : ∀ γ, Continuous (τ γ)
  dense : ∀ y, IsDense p (τ · y)

variable {Φ : Sys R Δ I (Y × Q → W)} {𝒮 : Submodule R (Y → W)} {Z : Set Y} {b : Y → Y₀} {τ : Δ → Y₀ → Q}

end

variable {K J : Type} [Field K] [NumberField K] [Fintype J] [DecidableEq J]

end ArtinAllFields.Cx
