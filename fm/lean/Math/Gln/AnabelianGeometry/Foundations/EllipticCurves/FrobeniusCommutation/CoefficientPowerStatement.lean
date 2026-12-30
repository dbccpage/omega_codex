import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.AgreementModuloFiltration
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def FrobeniusCoefficientPower : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R) (S : Sv P r)
    (w : S.Z) (n : ℕ) (δ : ℝ) (u u' : S.K), ρ ≤ δ → δ < 1 → U1 u → U1 u' → S.at w n - S.C.toCe.cl u ∈ S.C.toCe.G δ →
  (∀ j i, ‖S.C.co u' j i - S.C.co u j i ^ l ^ (2 * f)‖ ≤ δ) → S.at (S.V.π w) n - S.C.toCe.cl u' ∈ S.C.toCe.G δ

def ChordClassCoefficientPower : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (S : Sv P r) (x' y' : S.K) (e : Fin (r + 1) → ℕ),
  IsModelMapWithOrders E S x' y' e → ∀ δ' < (1 : ℝ), ∀ φ : Pt E.la.1 → S.C.toCe.Q,
  (∀ p ∈ NearOriginSubgroup E.la.1 1, φ p ∈ S.C.toCe.G 1 ∧ (p ∈ NearOriginSubgroup E.la.1 ρ → φ p ∈ S.C.toCe.G δ') ∧ ∀ p' ∈ NearOriginSubgroup E.la.1 1, φ (p + p') - φ p - φ p' ∈ S.C.toCe.G δ') →
  (∀ p₀ p₁ x₀ y₀ x₁ y₁, HasAffineCoordinates₂ p₀ x₀ y₀ → HasAffineCoordinates₂ p₁ x₁ y₁ → IsAwayFromConstantTerms S x' e x₀ → ‖y₀‖ = 1 → ‖x₁ - x₀‖ < 1 → ‖y₁ - y₀‖ < 1 →
    φ (p₁ - p₀) + S.C.toCe.cl (ep S x' y' x₀ y₀ x₁ y₁) ∈ S.C.toCe.G δ') →
  ∃ δ₂ < (1 : ℝ), δ' ≤ δ₂ ∧ ρ ≤ δ₂ ∧ ∀ z n, ∃ u u' : S.K, U1 u ∧ U1 u' ∧
    φ (E.γ (E.toSv.at z n)) - S.C.toCe.cl u ∈ S.C.toCe.G δ₂ ∧ φ (E.γ (E.toSv.at (E.V.π z) n)) - S.C.toCe.cl u' ∈ S.C.toCe.G δ₂ ∧
    ∀ j i, ‖S.C.co u' j i - S.C.co u j i ^ l ^ (2 * f)‖ ≤ δ₂

theorem frobeniusAgreement_of_coefficientPower (hFa : FrobeniusCoefficientPower) (hFp : ChordClassCoefficientPower) : FrobeniusAgreementModFiltration := by
  intro l f r _ k ρ R Ω κ _ _ _ P b a ε E S x' y' e J' hSh hUp z
  obtain ⟨δ', hδ', φ, h1, h2, h3⟩ := hUp ρ P.ul.2.2.2.1
  obtain ⟨δ₂, hδ₂, hd', hρ, hF⟩ := hFp l f r k ρ R Ω κ P b a ε E S x' y' e hSh δ' hδ' φ
    (fun p hp => ⟨(h1 p hp).1, (h1 p hp).2.1, (h1 p hp).2.2⟩) h3
  refine ⟨δ₂, hδ₂, fun n => ?_⟩
  obtain ⟨u, u', hu, hu', e1, e2, ec⟩ := hF z n
  have a1 : S.at (J' z) n - S.C.toCe.cl u ∈ S.C.toCe.G δ₂ := by
    have := add_mem (ringClassFiltration_mono S.C.toCe hd' (h2 z n)) e1
    rwa [sub_add_sub_cancel] at this
  have a2 : S.at (J' (E.V.π z)) n - S.C.toCe.cl u' ∈ S.C.toCe.G δ₂ := by
    have := add_mem (ringClassFiltration_mono S.C.toCe hd' (h2 (E.V.π z) n)) e2
    rwa [sub_add_sub_cancel] at this
  have b1 := hFa l f r k ρ R P S (J' z) n δ₂ u u' hρ hδ₂ hu hu' a1 ec
  have := sub_mem b1 a2
  rwa [sub_sub_sub_cancel_right] at this

end PadicSections.G.LocalCurveModels
