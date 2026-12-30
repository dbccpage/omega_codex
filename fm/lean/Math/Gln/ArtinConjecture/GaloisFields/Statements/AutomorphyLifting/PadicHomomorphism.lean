import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped NumberField Classical
open NumberField DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGalois.AutomorphyLiftingGlobalData
structure Four {K : Type} [Field K] [NumberField K] (σ τ : K ≃+* K) : Prop where
  cx : IsTotallyComplex K
  s2 : ∀ x, σ (σ x) = x
  t2 : ∀ x, τ (τ x) = x
  cm : ∀ x, σ (τ x) = τ (σ x)
  ns : ∀ w : InfinitePlace K, ∃ x, w (σ x) ≠ w x
  nst : ∀ w : InfinitePlace K, ∃ x, w (σ (τ x)) ≠ w x
  nt : ∃ (w : InfinitePlace K) (x : K), w (τ x) ≠ w x
def LamUnit : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ τ : K ≃+* K), Four σ τ →
  ∃ (m : ℕ) (u : Fin m → (𝓞 K)ˣ), 4 * m < Module.finrank ℚ K ∧ ∀ x : (𝓞 K)ˣ, σ ((x : 𝓞 K) : K) * ((x : 𝓞 K) : K) = 1 →
    τ ((x : 𝓞 K) : K) = ((x : 𝓞 K) : K) → ∃ (N : ℕ) (e : Fin m → ℤ), 0 < N ∧ x ^ N = ∏ i, u i ^ e i
def LamAbs : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (c c' : AbsGaloisRat) (σ τ : K ≃+* K), (∀ x : K, (σ x : Qb) = c x) →
  (∀ x : K, (τ x : Qb) = c' x) → Four σ τ → ∃ lam : AbsGaloisRat → ℚ_[p],
  (∀ x ∈ Gal K, ∀ y ∈ Gal K, lam (x * y) = lam x + lam y) ∧ ContinuousOn lam (Gal K) ∧
  (∀ h ∈ Gal K, lam (c * h * c⁻¹) = -lam h) ∧ (∀ h ∈ Gal K, lam (c' * h * c'⁻¹) = lam h) ∧ ∃ h ∈ Gal K, lam h ≠ 0
def L_abs : Prop := LamUnit → LamAbs
def L_lam : Prop := LamAbs → ArtinGalois.BNodes.Lam
end ArtinGalois.AutomorphyLiftingGlobalData
