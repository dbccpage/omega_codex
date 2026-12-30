import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.LocalFactors
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.WhittakerPairing
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence

def EllipticWhittakerZetaIntegrals : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n e : ℕ) (σ : LocalCorrespondence.Irr x n), 2 ≤ n → Odd n → ArtinGalois.EllipticPrimeRank.Ell e σ →
  ((∀ b : x.K, ‖b‖ ≤ 1 → D.ψ b = 1) ∧ ∃ b : x.K, ‖b‖ ≤ x.q ∧ D.ψ b ≠ 1) →
  ∃ V ∈ σ.Wh D.ψ, ∃ (B₀ Z₀ : ℂ) (k : ℤ), B₀ ≠ 0 ∧ Z₀ ≠ 0 ∧
    (∀ s : ℂ, LocalCorrespondence.iwasawaIntegral₂ D (fun a : x.G 1 => WhittakerUnipotentIntegral D n 1 (n - 1) (fun g => LocalCorrespondence.ev V (g.val * upperLeftBlockEmbed n a.val)) *
      absDetCpow a (s + ((n : ℂ) - 1 - 1) / 2)) = B₀ * ((x.q : ℂ) ^ (-s)) ^ k) ∧
    ∀ s : ℂ, LocalCorrespondence.iwasawaIntegral₂ D (fun a : x.G 1 => LocalCorrespondence.ev V (blockShiftPermMatrix n 1 * upperLeftBlockEmbed n a.val) * absDetCpow a (s + ((n : ℂ) - 1 - 1) / 2)) =
      Z₀ * ((x.q : ℂ) ^ (-s)) ^ (k + ((e * n : ℕ) : ℤ))

def EpsilonConductorOfZetaIntegrals : Prop := RankinSelbergFunctionalEquationOddRank → FacSt → GelfandKazhdanSupercuspidalGeneric → EllipticLevelIsSupercuspidal → EllipticWhittakerZetaIntegrals → EllipticEpsilonConductor
end ArtinGalois.EllipticWhittakerLocal
