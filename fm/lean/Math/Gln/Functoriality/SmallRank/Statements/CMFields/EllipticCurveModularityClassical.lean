import Mathlib
import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.Statement
import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Statement
open NumberField IsDedekindDomain
noncomputable section
namespace EllipticModularityCMField
variable {K : Type} [Field K] [NumberField K]

def IsCohomologicalForm (φ : RamanujanSelberg.G K 2 → ℂ) : Prop :=
  RamanujanSelberg.IsCuspForm φ ∧ (∀ z g, φ (RamanujanSelberg.blockScalarDiagonal 2 z * g) = φ g) ∧
  (∀ v : RamanujanSelberg.Pl K, IsOpen {k | ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v k) = φ g}) ∧
  ∀ τ : K →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ φ {1 / 2, -1 / 2}

def IsCuspidalModular (E : WeierstrassCurve K) : Prop :=
  ∃ φ : RamanujanSelberg.G K 2 → ℂ, IsCohomologicalForm φ ∧ ∀ v : RamanujanSelberg.Pl K, TotallyRealModularity.Good E v →
    ∃ α β : ℂ, RamanujanSelberg.Sat v φ {α, β} ∧ (TotallyRealModularity.a E v : ℂ) = ((√(RamanujanSelberg.q v) : ℝ) : ℂ) * (α + β)

def IsCMTypeOf (Φ : Finset (K →+* ℂ)) : Prop := ∀ τ, τ ∈ Φ ↔ ComplexEmbedding.conjugate τ ∉ Φ

structure IsHeckeChar (𝔪 : Ideal (𝓞 K)) (Φ : Finset (K →+* ℂ)) (ψ : Ideal (𝓞 K) → ℂ) : Prop where
  modulus : 𝔪 ≠ ⊥
  ne : ∀ I, I ≠ ⊥ → IsCoprime I 𝔪 → ψ I ≠ 0
  mul : ∀ I J, I ≠ ⊥ → J ≠ ⊥ → IsCoprime I 𝔪 → IsCoprime J 𝔪 → ψ (I * J) = ψ I * ψ J
  inf : ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ 𝔪 → ψ (Ideal.span {α}) = ∏ τ ∈ Φ, τ (α : K)

def HasCMCharacter (E : WeierstrassCurve K) : Prop :=
  ∃ (𝔪 : Ideal (𝓞 K)) (Φ : Finset (K →+* ℂ)) (ψ : Ideal (𝓞 K) → ℂ), IsCMTypeOf Φ ∧ IsHeckeChar 𝔪 Φ ψ ∧
    ∀ v : HeightOneSpectrum (𝓞 K), TotallyRealModularity.Good E v →
      IsCoprime v.asIdeal 𝔪 ∧ (TotallyRealModularity.a E v : ℂ) = ψ v.asIdeal + star (ψ v.asIdeal)

def Main : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (E : WeierstrassCurve K) [E.IsElliptic],
  (IsCuspidalModular E ∨ HasCMCharacter E) ∧ TotallyRealModularity.HasseWeil E ∧
    (¬ TotallyRealModularity.IsOfCMType E → ¬ HasCMCharacter E → TotallyRealModularity.SatoTate E)
end EllipticModularityCMField
