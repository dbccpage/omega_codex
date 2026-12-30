import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.HolomorphicVectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ZetaFunctional
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Scalars.Defs
noncomputable section
namespace ArtinSoluble.L.BerkovichSpaces
open Loc Blk
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} (F : Model 𝔈 K) (𝒱 : Weight N) (Fr : Frame K)

def etaForms {A : Type} [CommRing A] [Algebra ℂ_[p] A] (η : Fin N → Kˣ →* Aˣ) (χ : Chars Kˣ ℂ_[p]) : Set (Multivectors.EndValuedBanachSpace F 𝒱 →ₗ[ℂ_[p]] A) :=
  {Z | IsEta η (Multivectors.tr χ) {α | ∃ c, Multivectors.Level χ c α} Z}

def HasMultivector : Prop :=
  ∀ (A : Type) [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
    [NormedAlgebra ℂ_[p] A] [IsScalarTower (PadicAlgCl p) ℂ_[p] A] [FiniteDimensional ℂ_[p] A] [IsLocalRing A] (η : Fin N → Kˣ →* Aˣ),
    Multivectors.SmoothChars η → Multivectors.Generic η → ∀ m, IsGreatest (Set.range 𝒱.wt) m → ∀ β : Fin N → Kˣ →ₜ* Aˣ,
    (∀ k u, (β k u : A) = (algHom (fun _ => m) u : ℂ_[p]) • (η k u : A)) →
    ∃ (c : ℕ) (z : Transfer F.a (Multivectors.EndValuedBanachSpace F 𝒱) β), Interpolates (fun χ => {α | Multivectors.Level χ c α}) (etaForms F 𝒱 η) z ∧
      ∃ n > 0, ∀ s Φ, IsCc Φ → ∃ ζ : A, (IsUnitFn η Φ → IsUnit ζ) ∧ ∀ χ, Good n 𝒱.low χ → ∀ Z ∈ etaForms F 𝒱 η χ,
        Z (F.tM s 𝒱 χ Φ) = ζ * (∏ i, 𝒱.fact (integerWeights χ (F.emb (s, i))) : ℕ) * z χ Z fun j => Fr.exp _ (F.emb (s, j.2))
end ArtinSoluble.L.BerkovichSpaces
