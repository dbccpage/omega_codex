import Gln.Functoriality.SmallRank.AutomorphicForms.GenericTransfer.ShahidiLocalCoefficient
open NumberField Matrix MeasureTheory Filter
noncomputable section
namespace LocalCoefficients
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
section
variable {F : Type} [Field F] [NumberField F] (v : Pl F) (m n : ℕ)
def LongWeylElementProperties (w : Sp (m + n) (Fv F v)) : Prop :=
  (∀ u ∈ MaximalParabolicRadical₂ v m n, w⁻¹ * u * w ∈ localUnipotentRadicalSp v (-maximalParabolicCocharacter m n)) ∧ (∀ u ∈ localUnipotentRadicalSp v (-maximalParabolicCocharacter m n), w⁻¹ * u * w ∈ MaximalParabolicRadical₂ v m n) ∧
  ∀ u ∈ unipotentRadicalSp (wtB (m + n)) (Fv F v), u ∈ MaximalParabolicLevi v m n →
    w⁻¹ * u * w ∈ unipotentRadicalSp (wtB (m + n)) (Fv F v) ∧ genericCharacterArg 2⁻¹ (w⁻¹ * u * w) = genericCharacterArg 2⁻¹ u
theorem w0_eq : w0 v m n = Classical.epsilon (LongWeylElementProperties v m n) := rfl
variable {v m n} (ψ : AddChar (Fv F v) Circle) (ρ : Rp (GLv (Fin m) v)) (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ))
structure LcDat : Prop where
  cont : Continuous ψ
  ne : ψ ≠ 1
  pos : 0 < m
  good : ρ.Good
  gen : AutomorphicRepresentationsGL.Generic ρ ψ⁻¹
  wm : IsWhittakerModel₂ ψ 𝒲
abbrev InducedSectionsIdentity (s : ℂ) := Sec ψ ρ 𝒲 1 (s + (n + (m + 1) / 2))
abbrev InducedSectionsLongWeyl (s : ℂ) := Sec ψ ρ 𝒲 (w0 v m n) (s - (n + (m + 1) / 2))
def LcP (s C : ℂ) : Prop := ∀ Λ Λ', IsWF ψ (InducedSectionsIdentity ψ ρ 𝒲 s) Λ → IsWF ψ (InducedSectionsLongWeyl ψ ρ 𝒲 s) Λ' →
  ∀ f ∈ InducedSectionsIdentity ψ ρ 𝒲 s, Λ f = C * Λ' (intertwiningIntegral f)
theorem lcoef_eq (s : ℂ) : lcoef ψ ρ 𝒲 s = Classical.epsilon (LcP ψ ρ 𝒲 s) := rfl
def WhittakerFunctionalSpans (I : Set (Sp (m + n) (Fv F v) → ℂ)) : Prop := (∃ Λ, IsWF ψ I Λ) ∧ ∀ Λ, IsWF ψ I Λ →
  (∃ f ∈ I, Λ f ≠ 0) ∧ (∀ Λ', IsWF ψ I Λ' → ∀ f ∈ I, Λ' f = Λ f) ∧
  ∀ Λ' : (Sp (m + n) (Fv F v) → ℂ) →ₗ[ℂ] ℂ,
    (∀ f ∈ I, ∀ u ∈ unipotentRadicalSp (wtB (m + n)) (Fv F v), Λ' (rt u f) = (ψ (genericCharacterArg 2⁻¹ u) : ℂ)⁻¹ * Λ' f) →
    ∃ c : ℂ, ∀ f ∈ I, Λ' f = c * Λ f
def IntertwiningAndJacquetConvergeAt (s : ℂ) : Prop := ∀ f ∈ InducedSectionsIdentity ψ ρ 𝒲 s,
  (∀ g, Integrable (fun u : MaximalParabolicRadical₂ v m n => f ((w0 v m n)⁻¹ * u.1 * g)) (dN v m n)) ∧
  intertwiningIntegral f ∈ InducedSectionsLongWeyl ψ ρ 𝒲 s ∧ (∀ g, intertwiningIntegral (rt g f) = rt g (intertwiningIntegral f)) ∧ ∀ Λ, IsWF ψ (InducedSectionsIdentity ψ ρ 𝒲 s) Λ →
    Λ f = ∫ u, f ((w0 v m n)⁻¹ * u.1) * (ψ (genericCharacterArg 2⁻¹ u.1) : ℂ) ∂dN v m n
def WhittakerIntertwiningNonvanishing (s : ℂ) : Prop := ∃ Λ', IsWF ψ (InducedSectionsLongWeyl ψ ρ 𝒲 s) Λ' ∧ ∃ f ∈ InducedSectionsIdentity ψ ρ 𝒲 s, Λ' (intertwiningIntegral f) ≠ 0
def LcAt (s : ℂ) : Prop := (∀ C, LcP ψ ρ 𝒲 s C ↔ C = lcoef ψ ρ 𝒲 s) ∧ lcoef ψ ρ 𝒲 s ≠ 0
end
def W0 : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (m n : ℕ), LongWeylElementProperties v m n (w0 v m n)
def W0u : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (m n : ℕ) w w', LongWeylElementProperties v m n w → LongWeylElementProperties v m n w' →
  ∃ z ∈ MaximalParabolicLevi v m n, (∀ l ∈ MaximalParabolicLevi v m n, z * l = l * z) ∧ ∃ u ∈ unipotentRadicalSp (wtB (m + n)) (Fv F v), u ∈ MaximalParabolicLevi v m n ∧ w' = w * z * u
def UnipotentHaarMeasure : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (m n : ℕ),
  (dN v m n).IsHaarMeasure ∧ dN v m n {u | u.1 ∈ Kv (m + n) v} = 1
def InducedWhittakerUnique : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (m n : ℕ) ψ (ρ : Rp (GLv (Fin m) v))
  (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)), LcDat ψ ρ 𝒲 → ∀ z,
  WhittakerFunctionalSpans ψ (Sec ψ ρ 𝒲 1 z) ∧ WhittakerFunctionalSpans ψ (Sec ψ ρ 𝒲 (w0 v m n) z)
def IntertwiningOperatorSpecification : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (m n : ℕ) ψ (ρ : Rp (GLv (Fin m) v))
  (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)), LcDat ψ ρ 𝒲 → ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → IntertwiningAndJacquetConvergeAt ψ ρ 𝒲 s
def LcCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (m n : ℕ) ψ (ρ : Rp (GLv (Fin m) v))
  (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)), LcDat ψ ρ 𝒲 → ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re →
    (WhittakerIntertwiningNonvanishing ψ ρ 𝒲 s ↔ ∃ C, LcP ψ ρ 𝒲 s C) ∧ (WhittakerIntertwiningNonvanishing ψ ρ 𝒲 s → LcAt ψ ρ 𝒲 s)
def LcSpec_ (m n : ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) ψ (ρ : Rp (GLv (Fin m) v))
  (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)), LcDat ψ ρ 𝒲 → ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → LcAt ψ ρ 𝒲 s
def LcSpec : Prop := ∀ m n, LcSpec_ m n
end LocalCoefficients
