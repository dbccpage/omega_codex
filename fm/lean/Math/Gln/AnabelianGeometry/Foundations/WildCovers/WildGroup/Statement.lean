import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.LinesMain
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.LowLevels
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.KummerStatements
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.LinesLinearAlgebra

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

def WildCharacterTheorem : Prop :=
  ∀ (p q d : ℕ) [Fact p.Prime] [Fact q.Prime] (x : Fin d → ℂ_[q]), 4 ≤ d →
    (∀ I : Finset (Fin d), I.card = 4 → LinearIndependent ℚ_[q] (fun i : I => x i)) → q ≠ p →
    p ≠ 2 → ∀ (M0 v D c0 : ℕ) (c3 : ℤ) (K2 : Subfield ℂ_[q]) (ψ : ℂ_[q] ≃+* ℂ_[q])
      (rq : Fin D → ℤ_[q]) (Lg : ℂ_[q] → ℂ_[q]) (a la : Fin d → ℂ_[q]),
    ‖(M0 : ℂ_[q])‖ = (q : ℝ) ^ (-(v : ℤ)) → (∀ z, ‖ψ z‖ = ‖z‖) → (∀ z ∈ K2, ψ z ∈ K2) →
    IsBoundedEquivariantLog Lg ψ K2 c3 → (∀ i, Lg (a i) = (M0 : ℂ_[q]) * la i) →
    (∀ i, x i = ∑ s : Fin D, PadicIntToPadicComplex₇ (rq s) * (ψ ^ (s : ℕ)) (la i)) →
    ∃ M₁ : ℕ, ∀ m, M₁ ≤ m → ∀ (g : ℕ) (k : Type) [Field k]
      (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
      (m0 : ℕ) (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p)
      (P : Subgroup (AbsGaloisGroup k)) (κ : Fin d → (P →* (PadicAlgCl p)ˣ)) (b : Fin d → ℂ_[q])
      (K2μ Em : Subfield ℂ_[q]) (r : Fin D → ℤ),
      K2 ≤ K2μ → K2μ ≤ Em → (∀ s, ((r s : ℤ_[q]) - rq s) ∈ Ideal.span {(q : ℤ_[q]) ^ m}) →
      KummerTrivialProductIsPower (q ^ m) κ b Em → ReciprocityAtZeros (q ^ m) M0 b a K2 Em →
      KummerClassOfPowerAnnihilated (q ^ m) D ψ r K2μ Em → PrincipalUnitCohomologyBound (q ^ m) c0 K2 K2μ →
      q ≠ 2 → 1 ≤ m0 → m0 ≤ m → (p : ZMod q) = -1 → Dt ^ (q ^ m) = 1 →
      (∀ γ, Dt * ρ γ = ρ γ * Dt) → IsPrimitiveRoot ζ (q ^ m) →
      DeckEigenspaceLevelDimension q m m0 d Dt ζ → DeckEigenspaceReduction ρ q m m0 Dt ζ P d κ → WildGroupTrivialOnLowLevels ρ q m m0 Dt ζ P →
      WildGroupKummerCharacters ρ χ q m P d κ → ActsAsScalarOnPrimitivePart ρ χ q m Dt ζ →
      ∃ w, WildOut p g k ρ χ q m m0 Dt ζ P d κ w

theorem wildCharacterTheorem_of_kummerBound (hSS : PrimitiveScalarLogarithm) (hKC : KummerBoundFromReciprocity) : WildCharacterTheorem := by
  intro p q d _ _ x hd hx hqp hp2 M0 v D c0 c3 K2 ψ rq Lg a la hM0 hψn hψK hLg hLa hxf
  obtain ⟨M₁, hM₁⟩ := wildDataFromFourIndependence_holds p q d x ((c0 : ℤ) + c3 + v) hd hx hqp
  refine ⟨M₁, fun m hm g k _ ρ χ m0 Dt ζ P κ b K2μ Em r h1 h2 hr hT hR hP hH hq2 hm0 hm0m hpq
    hDt1 hDt2 hζ hE hRed hLow hG hS => ?_⟩
  obtain ⟨w, hw⟩ := exists_wildEigenlines deck_eigenspace_lines hSS hp2 (Fact.out : q.Prime) hq2 hqp hm0 hm0m hpq
    hDt1 hDt2 hζ hE hRed hLow hG hS
  have hK : CharacterKummerBound q κ x ((m : ℤ) - ((c0 : ℤ) + c3 + v)) :=
    hKC P (PadicAlgCl p)ˣ q d m M0 v D c0 c3 κ b a la x K2 K2μ Em ψ r rq Lg h1 h2 hψn hψK hM0
      hT hR hP hH hLg hLa hr hxf
  exact ⟨w, hM₁ m hm g k ρ χ m0 Dt ζ P κ w hw hK⟩

end Y
end PadicSections
