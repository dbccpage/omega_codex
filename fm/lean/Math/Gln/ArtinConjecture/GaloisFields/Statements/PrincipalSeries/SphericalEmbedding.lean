import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGalois.PrincipalSeriesJacquet
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
section defs
variable {x : LocalCorrespondence.LF} {n : ℕ}
def HasNoNormLinkedPair (C : Fin n → (x.Kˣ →* ℂˣ)) : Prop :=
  ∀ k l : Fin n, k < l → ¬ ∀ z : x.Kˣ, ((C k z : ℂˣ) : ℂ) = ((C l z : ℂˣ) : ℂ) * (‖(z : x.K)‖ : ℂ)
def normalisedBorelCharacter (C : Fin n → (x.Kˣ →* ℂˣ)) (b : GL (Fin n) x.K) : ℂ :=
  ∏ k : Fin n, cK (C k) (b.val k k) * (‖b.val k k‖ : ℂ) ^ (((n : ℂ) - 1 - 2 * (k.val : ℂ)) / 2)
def BorelFun (σ : LocalCorrespondence.Irr x n) (C : Fin n → (x.Kˣ →* ℂˣ)) (Λ : σ.V →ₗ[ℂ] ℂ) : Prop :=
  ∀ (b : GL (Fin n) x.K) (a : σ.V), b.val.BlockTriangular id → Λ (σ.π b a) = normalisedBorelCharacter C b * Λ a
end defs
def SphEmb : Prop := ∀ (x : LocalCorrespondence.LF) (n i c : ℕ) (σ : LocalCorrespondence.Irr x n), i ≤ n → 1 ≤ c → ∀ (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ),
  IsChi c ϖ χ → ∀ (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ), IsPair χ i A B → Apart ϖ i A B →
    JacquetGenEigenspace σ ϖ χ i A B ≠ ⊥ → ∃ C : Fin n → (x.Kˣ →* ℂˣ), IsOrderingOfConcatenation C A B ∧ HasNoNormLinkedPair C ∧
      ∃ Λ : σ.V →ₗ[ℂ] ℂ, Λ ≠ 0 ∧ BorelFun σ C Λ
def GenericFullOfSphericalEmbedding : Prop := SphEmb → GenSphFull
end ArtinGalois.PrincipalSeriesJacquet
