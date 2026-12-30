import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.EigenfunctionDivisors
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

def CoverPairingOnTwoCovers : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ (l : ℕ) [Fact l.Prime], l ≠ p → ∀ C C' : Cv k Ω, C.IsCurveModelWithThetaCharacteristic → C'.IsCurveModelWithThetaCharacteristic →
  ∀ (T₀ : ThetaVarietyData k Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 k k Ω) T₀ Φ d η i → T₀.IsThetaVariety p k C.g →
  ∀ (r : ℕ) (T : ThetaVarietyData k Ω), T.IsThetaVariety p k ((r + 1) * C.g) →
  ∀ (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀),
    Pw k T₀ T ι pr → PwK k T₀ T ι pr →
  ∀ (ζ : ℕ → Ω) (ι₀ : (Fin (2 * C.g) → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (Ψ : Matrix (Fin (2 * C.g)) (Fin (2 * C.g)) ℤ_[l]),
    ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ → ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T₀ ζ ι₀ Ψ →
  ∀ (c : Fin (r + 1) → ℤ_[l]) (n : ℕ), c 0 = 1 → n ≠ 0 →
  ∀ π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C' T π' →
  ∀ πY : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T,
    (∀ (V : C.CurvePlace₂) (y : T₀.M), (i y : C.Dv) = C.pnt V - C.pnt C.inf → πY V = ι 0 (-(n : ℤ) • ZarhinThetaJacobians.cl T₀ y)) →
  ∀ (L : Subfield k) (F₁ : Subfield C.F) (Δ : CoordinateDerivation₂ C) (D : Ω → Ω) (ks : C.F → Ω),
    SL p L → IsFormOver₂ C L F₁ → DerOn (iO L) D → IsKodairaSpencerMapAlongForm Δ L F₁ D ks → Jac →
  ∀ (F₁' : Subfield C'.F) (Δ' : CoordinateDerivation₂ C') (ks' : C'.F → Ω), IsFormOver₂ C' L F₁' → IsKodairaSpencerMapAlongForm Δ' L F₁' D ks' →
  ∀ (G G' : Type) [CommGroup G] [Fintype G] [CommGroup G'] [Fintype G']
    (φ : G →* G') (Cm Cm' : Cv k Ω) (j : C.F →ₐ[Ω] Cm.F) (j' : C'.F →ₐ[Ω] Cm'.F)
    (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)) (ρ' : G' →* (Cm'.F ≃ₐ[Ω] Cm'.F)) (χ : G →* Ωˣ) (s : ℕ)
    (v : Fin (2 * C.g) → ℚ_[l]) (X₀ : T₀.M) (P : Cm'.CurvePlace₂) (X : Cm.Dv),
    Function.Injective φ → (∃ a : ℕ, Fintype.card G' = l ^ a) → Cm.IsCurveModelWithThetaCharacteristic → Cm'.IsCurveModelWithThetaCharacteristic → Cov C Cm j ρ →
    Cov C' Cm' j' ρ' → 1 ≤ s → orderOf χ = l ^ s → ZarhinThetaJacobians.cl T₀ X₀ = ι₀ v → Kx j ρ χ (i X₀ : C.Dv) →
    (∀ ψ : G' →* Ωˣ, ∃ (v' : Fin (2 * C.g) → ℚ_[l]) (A : T.M) (D' : C'.Dv) (X' : T₀.M),
      ZarhinThetaJacobians.cl T A = cv ι ι₀ c v' ∧ HasThetaPullbackDatum C' T π' A D' ∧ Kx j' ρ' ψ D' ∧ ZarhinThetaJacobians.cl T₀ X' = ι₀ (n • v') ∧
      Kx j ρ (ψ.comp φ) (i X' : C.Dv)) →
    Cm'.IsGenericPointOver (k0 k k Ω) P → Cor k Cm P ρ (ρ'.comp φ) (rm l s χ) X →
  ∀ (Δm : CoordinateDerivation₂ Cm) (Δm' : CoordinateDerivation₂ Cm'), Δm.t₀ = j Δ.t₀ → Δm'.t₀ = j' Δ'.t₀ → IsAdmissibleClassFunction p Δm ρ (rm l s χ) →
  ∀ (F₂ : Subfield Cm.F) (F₂' : Subfield Cm'.F), IsFormOver₂ Cm L F₂ → IsFormOver₂ Cm' L F₂' →
  ∀ (ks₂ : Cm.F → Ω) (ks₂' : Cm'.F → Ω), IsKodairaSpencerMapAlongForm Δm L F₂ D ks₂ → IsKodairaSpencerMapAlongForm Δm' L F₂' D ks₂' →
    (∀ q ∈ B.LSp (2 • Δ.K₀), ks₂ (j q) = Fintype.card G * ks q) →
    (∀ g : G, ∀ q ∈ B.LSp (2 • Δm.K₀), ks₂ (ρ g q) = ks₂ q) →
    (∀ q ∈ B.LSp (2 • Δ'.K₀), ks₂' (j' q) = Fintype.card G' * ks' q) →
    (∀ g : G', ∀ q ∈ B.LSp (2 • Δm'.K₀), ks₂' (ρ' g q) = ks₂' q) →
  ∀ (A₀ : Δm.FormsWithBoundedPoles 0 →ₗ[Ω] Δm'.FormsWithBoundedPoles 0) (B₀ : Δm'.FormsWithBoundedPoles 0 →ₗ[Ω] Δm.FormsWithBoundedPoles 0), (A₀ ≠ 0 ∨ B₀ ≠ 0) →
    IsCartierCompatiblePair p Δm Δm' ρ (ρ'.comp φ) (rm l s χ) A₀ B₀ →
    (∀ (h : Δm.FormsWithBoundedPoles 0) (η : Δm'.FormsWithBoundedPoles 0), ks₂' ((A₀ h : Cm'.F) * η) = -ks₂ ((h : Cm.F) * (B₀ η : Cm.F))) →
  ∀ E c' : ℕ, ∃ (a : ℕ) (v'' : Fin (2 * C.g) → ℚ_[l]) (w : Fin (2 * C.g) → ℤ_[l]), ¬ l ∣ a ∧
    (n : ℚ_[l]) • v'' = (a : ℚ_[l]) • v + (fun i => (w i : ℚ_[l])) ∧
    ∀ x : T.M, ZarhinThetaJacobians.cl T x = cv ι ι₀ c (((p : ℚ_[l]) ^ E)⁻¹ • v'') →
      ∃ (D₁ : C.Dv) (D₁' : C'.Dv) (A : Δ.FormsWithBoundedPoles (p ^ E • D₁) →ₗ[Ω] C'.F)
        (B' : Δ'.FormsWithBoundedPoles (-(p ^ E • D₁')) →ₗ[Ω] C.F),
        HasThetaPullbackDatum C T πY x D₁ ∧ HasThetaPullbackDatum C' T π' x D₁' ∧ IsCompatibleDifferentialMapPair p Δ Δ' ks ks' E c' D₁ D₁' A B'

end PadicSections.G.Mv
