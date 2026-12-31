import Mathlib
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] {N : ℕ}

def rep (ρ : Gal(L/F) →* GL (Fin N) ℂ) : Representation ℂ Gal(L/F) (Fin N → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp ((Units.coeHom _).comp ρ)

variable (L) in
structure FrobAt (v : HeightOneSpectrum (𝓞 F)) where
  P : Ideal (𝓞 L)
  prime : P.IsPrime
  lies : P.LiesOver v.asIdeal
  σ : MulAction.stabilizer Gal(L/F) P
  frob : ∀ x : 𝓞 L, (σ : Gal(L/F)) • x - x ^ Ideal.absNorm v.asIdeal ∈ P

def FrobAt.euler {v : HeightOneSpectrum (𝓞 F)} (Φ : FrobAt L v) (ρ : Gal(L/F) →* GL (Fin N) ℂ)
    (x : ℂ) : ℂ :=
  LinearMap.det (1 - x • Representation.toInvariants
    ((rep ρ).comp (MulAction.stabilizer Gal(L/F) Φ.P).subtype)
    (Φ.P.inertia (MulAction.stabilizer Gal(L/F) Φ.P)) Φ.σ)

def IsArtinLFunction (ρ : Gal(L/F) →* GL (Fin N) ℂ) (Λ : ℂ → ℂ) : Prop :=
  ∀ (Φ : ∀ v : HeightOneSpectrum (𝓞 F), FrobAt L v) (s : ℂ), 1 < s.re →
    HasProd (fun v => ((Φ v).euler ρ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (Λ s)

def Artin : Prop := ∀ (F L : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field L] [Algebra F L]
  [IsGalois F L] (N : ℕ) (ρ : Gal(L/F) →* GL (Fin N) ℂ), Continuous ρ → (rep ρ).IsIrreducible → ρ ≠ 1 →
  (∀ (φ : L →+* ℂ) (c : Gal(L/F)), ComplexEmbedding.IsConj φ c → ∃ a : ℂ, rep ρ c = a • 1) →
  ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ IsArtinLFunction ρ Λ

def Dedekind : Prop := ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K]
  [NumberField K] [Algebra F K], IsTotallyReal K ∨ IsCMField K →
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → dedekindZeta K s = g s * dedekindZeta F s

def FrobeniusExistsAtEveryPlace : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsGalois F L]
  (v : HeightOneSpectrum (𝓞 F)), Nonempty (FrobAt L v)
def TrivialArtinLIsZeta : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L],
  IsArtinLFunction (1 : Gal(L/F) →* GL (Fin 1) ℂ) (dedekindZeta F)
def ArtinLIsDirichletL : Prop := ∀ (L : Type) [Field L] [Algebra ℚ L] [IsGalois ℚ L] (m : ℕ) [NeZero m] (ζ : L)
  (χ : DirichletCharacter ℂ m) (ρ : Gal(L/ℚ) →* GL (Fin 1) ℂ), IsPrimitiveRoot ζ m → χ.IsPrimitive →
  (∀ (σ : Gal(L/ℚ)) (a : ℕ), σ ζ = ζ ^ a → (ρ σ).val 0 0 = χ a) → IsArtinLFunction ρ χ.LFunction
end ArtinSatoTate
