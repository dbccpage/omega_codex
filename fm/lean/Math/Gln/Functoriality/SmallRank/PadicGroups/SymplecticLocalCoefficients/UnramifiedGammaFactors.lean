import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.Statement
import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.Defs
open NumberField Matrix MeasureTheory Filter
noncomputable section
namespace LocalCoefficients
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymmetricPowerDeduction SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
def GamEqU {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ} (ψ : AddChar (Fv F v) Circle)
    (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) {N : ℕ} (Pi : Rp (GLv (Fin N) v)) : Prop :=
  ∀ (τ ρ : Rp (GLv (Fin 1) v)) P Pd ε Q Qd η, τ.Sph →
  SC τ → SC ρ → IsDual τ ρ → HasPairLAndEpsilonFactors Pi τ ψ P Pd ε → HasPairLAndEpsilonFactors (triv (GLv (Fin 1) v)) τ ψ Q Qd η →
  ∃ (c : ℂ) (k : ℤ) (x₀ : ℝ), c ≠ 0 ∧ ∀ s : ℂ, x₀ < s.re →
    lcoef ψ ρ 𝒲 s * gammaFactorRatio v Q Qd s / lcoef (n := 0) ψ ρ ⊤ s = c * (qv v : ℂ) ^ (k * s) * gammaFactorRatio v P Pd s
theorem gamEqU_of {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ} {ψ : AddChar (Fv F v) Circle}
    {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} {N : ℕ} {Pi : Rp (GLv (Fin N) v)} (h : GamEq ψ 𝒲 Pi) : GamEqU ψ 𝒲 Pi :=
  fun τ ρ P Pd ε Q Qd η _ => h 1 τ ρ P Pd ε Q Qd η
def GammaEqUnramifiedChar : Prop := ∀ (K : TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) v 𝒲 t (Pi : Rp (GLv (Fin (2 * n + 1)) v)), 0 < n →
  IsWhittakerModel₂ (locPsi ψ v) 𝒲 → OddUnram v (locPsi ψ v) → (∃ W ∈ 𝒲, IsNormalizedSphericalSp W) → SubFn (unramifiedPrincipalSeries (n := n) v t) 𝒲 →
  Pi.Good → IsUnramifiedSatakeParameter t (rec' (WeilDeligneTheory.pt K v) _ Pi) → AutomorphicRepresentationsGL.Generic Pi (locPsi ψ v) → GamEqU (locPsi ψ v) 𝒲 Pi
theorem gammaEqUnramifiedChar_of_CKe (h : CKe) : GammaEqUnramifiedChar := fun K S0 n ψ v 𝒲 t Pi a b c d e f g i => gamEqU_of (h K S0 n ψ v 𝒲 t Pi a b c d e f g i)
def LcUnr : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : AdelicSymplecticBasics.Pl F) (n : ℕ) (ψ : AddChar (Fv F v) Circle)
  (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) t (ρ : Rp (GLv (Fin 1) v)) (r : ℂ), 0 < n → Continuous ψ → IsWhittakerModel₂ ψ 𝒲 →
  OddUnram v ψ → (∃ W ∈ 𝒲, IsNormalizedSphericalSp W) → SubFn (unramifiedPrincipalSeries v t) 𝒲 → ρ.Good → ρ.Sph →
  (∀ y, ρ.π (tμ 1 v 1) y = r • y) → ∃ (c : ℂ) (k : ℤ) (x₀ : ℝ), c ≠ 0 ∧ ∀ s : ℂ, x₀ < s.re →
    lcoef ψ ρ 𝒲 s = c * (qv v : ℂ) ^ (k * s) * ((1 - r * (qv v : ℂ) ^ (-s)) / (1 - r⁻¹ * (qv v : ℂ) ^ (-(1 - s)))) *
      ∏ a : Fin n ⊕ Fin n, (1 - soEig t (some a) * r * (qv v : ℂ) ^ (-s)) /
        (1 - soEig t (some a) * r⁻¹ * (qv v : ℂ) ^ (-(1 - s)))
end LocalCoefficients
