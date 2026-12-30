import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Statement
import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace TotallyRealModularity
def RealJModularityAwayFrom0And1728 : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic],
  IsCMField.complexConj K W.j = W.j → W.j ≠ 0 → W.j ≠ 1728 →
  ∃ S : RamanujanSelberg.RealIsobaricSum K, S.rank = 2 ∧ S.Unitary ∧ (∀ τ, S.HasIsobaricInfinitesimalCharacter τ {1 / 2, -1 / 2}) ∧
    ∀ v, Good W v → ∃ α β : ℂ, S.HasIsobaricSatakeParameters v {α, β} ∧ α * β = 1 ∧ (√(q v) : ℝ) * (α + β) = a W v
def genusTwoFrobeniusTrace {R κ : Type} [CommRing R] [Field κ] [Fintype κ] (φ : R →+* κ) (f : R[X]) : ℤ :=
  -(∑ x : κ, quadraticChar κ (f.eval₂ φ x)) - quadraticChar κ (φ (f.coeff 6))
def sextic {R : Type} [CommRing R] (D a b c e : R) : R[X] :=
  C a * X ^ 6 + C b * X ^ 5 + C c * X ^ 4 + C e * X ^ 3 + C (c * D) * X ^ 2 + C (b * D ^ 2) * X + C (a * D ^ 3)
def ReciprocalGenusTwoModularity : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (D a b c e : 𝓞 F),
  (∀ φ : F →+* ℝ, 0 < φ D) → Squarefree ((sextic D a b c e).map (algebraMap (𝓞 F) F)) →
  5 ≤ (sextic D a b c e).natDegree →
  ∃ S : RamanujanSelberg.RealIsobaricSum F, S.rank = 4 ∧ S.Unitary ∧ (∀ τ, S.HasIsobaricInfinitesimalCharacter τ {1 / 2, 1 / 2, -1 / 2, -1 / 2}) ∧
    ∀ᶠ v in cofinite, ∃ s, S.HasIsobaricSatakeParameters v s ∧ ∀ (κ : Type) [Field κ] [Fintype κ] (φ : 𝓞 F →+* κ) (k : ℕ),
      RingHom.ker φ = v.asIdeal → Fintype.card κ = q v ^ k →
      (s.map (· ^ k)).sum * (√(q v) : ℝ) ^ k = genusTwoFrobeniusTrace φ (sextic D a b c e)
end TotallyRealModularity
