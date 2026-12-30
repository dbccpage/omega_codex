import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.EigenfunctionDivisors
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

def NVp {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {Cm Cm' : Cv k Ω} (Δm : CoordinateDerivation₂ Cm) (Δm' : CoordinateDerivation₂ Cm')
    {G G' : Type} [CommGroup G] [Fintype G] [CommGroup G'] [Fintype G'] (φ : G →* G')
    (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)) (ρ' : G' →* (Cm'.F ≃ₐ[Ω] Cm'.F))
    (A₀ : Δm.FormsWithBoundedPoles 0 →ₗ[Ω] Δm'.FormsWithBoundedPoles 0) (B₀ : Δm'.FormsWithBoundedPoles 0 →ₗ[Ω] Δm.FormsWithBoundedPoles 0) (ψ : G' →* Ωˣ) : Prop :=
  (∃ h : Δm.FormsWithBoundedPoles 0, IsCharacterEigenvector ρ (ψ.comp φ) (h : Cm.F) ∧
      ∑ g : G', (((ψ g)⁻¹ : Ωˣ) : Ω) • Δm'.sh (ρ' g) ((A₀ h : Δm'.FormsWithBoundedPoles 0) : Cm'.F) ≠ 0) ∨
    ∃ η : Δm'.FormsWithBoundedPoles 0, IsCharacterEigenvector ρ' ψ⁻¹ (η : Cm'.F) ∧ B₀ η ≠ 0

def NonzeroIsotypicCharacterExists : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ (l : ℕ) [Fact l.Prime], l ≠ p →
  ∀ C C' Cm Cm' : Cv k Ω, C.IsCurveModelWithThetaCharacteristic → C'.IsCurveModelWithThetaCharacteristic → Cm.IsCurveModelWithThetaCharacteristic → Cm'.IsCurveModelWithThetaCharacteristic → ∀ (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C'),
  ∀ (G G' : Type) [CommGroup G] [Fintype G] [CommGroup G'] [Fintype G'] (φ : G →* G'),
    Function.Injective φ → (∃ a : ℕ, Fintype.card G' = l ^ a) →
  ∀ (j : C.F →ₐ[Ω] Cm.F) (j' : C'.F →ₐ[Ω] Cm'.F) (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F))
    (ρ' : G' →* (Cm'.F ≃ₐ[Ω] Cm'.F)), Cov C Cm j ρ → Cov C' Cm' j' ρ' →
  ∀ (χ : G →* Ωˣ) (s : ℕ), 1 ≤ s → orderOf χ = l ^ s →
  ∀ (Δm : CoordinateDerivation₂ Cm) (Δm' : CoordinateDerivation₂ Cm'), Δm.t₀ = j Δ.t₀ → Δm'.t₀ = j' Δ'.t₀ →
  ∀ (A₀ : Δm.FormsWithBoundedPoles 0 →ₗ[Ω] Δm'.FormsWithBoundedPoles 0) (B₀ : Δm'.FormsWithBoundedPoles 0 →ₗ[Ω] Δm.FormsWithBoundedPoles 0), (A₀ ≠ 0 ∨ B₀ ≠ 0) →
    IsCartierCompatiblePair p Δm Δm' ρ (ρ'.comp φ) (rm l s χ) A₀ B₀ →
    ∃ (ψ : G' →* Ωˣ) (a : ℕ), ¬ l ∣ a ∧ ψ.comp φ = χ ^ a ∧ NVp Δm Δm' φ ρ ρ' A₀ B₀ ψ

def CharacterRootsArePowers : Prop :=
  ∀ (l p : ℕ), l.Prime → p.Prime → l ≠ p → ∀ (G' Ω : Type) [CommGroup G'] [Fintype G'] [Field Ω],
    (∃ a : ℕ, Fintype.card G' = l ^ a) → ∀ (ψ : G' →* Ωˣ) (E : ℕ),
    ∃ m : ℕ, ¬ l ∣ m ∧ (ψ ^ m) ^ (p ^ E) = ψ

def EigenfunctionDivisorClassMultiple : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ C Cm : Cv k Ω, C.IsCurveModel → Cm.IsCurveModel → ∀ (G : Type) [CommGroup G] [Fintype G]
    (j : C.F →ₐ[Ω] Cm.F) (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)), Cov C Cm j ρ →
  ∀ (χ₁ χ₂ : G →* Ωˣ) (a : ℕ) (D₁ D₂ : C.Dv), χ₁ = χ₂ ^ a → Kx j ρ χ₁ D₁ → Kx j ρ χ₂ D₂ →
    D₁ - a • D₂ ∈ B.Prin Ω C.F

def PullbackClassDependsOnClass : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData k Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (A x : T.M) (D : C.Dv), HasThetaPullbackDatum C T π A D → ZarhinThetaJacobians.cl T x = ZarhinThetaJacobians.cl T A → HasThetaPullbackDatum C T π x D

def PrB : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ (l : ℕ) [Fact l.Prime], l ≠ p →
  ∀ C C' Cm Cm' : Cv k Ω, C.IsCurveModelWithThetaCharacteristic → C'.IsCurveModelWithThetaCharacteristic → Cm.IsCurveModelWithThetaCharacteristic → Cm'.IsCurveModelWithThetaCharacteristic →
  ∀ (L : Subfield k) (F₁ : Subfield C.F) (Δ : CoordinateDerivation₂ C) (D : Ω → Ω) (ks : C.F → Ω),
    SL p L → IsFormOver₂ C L F₁ → DerOn (iO L) D → IsKodairaSpencerMapAlongForm Δ L F₁ D ks → Jac →
  ∀ (F₁' : Subfield C'.F) (Δ' : CoordinateDerivation₂ C') (ks' : C'.F → Ω), IsFormOver₂ C' L F₁' → IsKodairaSpencerMapAlongForm Δ' L F₁' D ks' →
  ∀ (G G' : Type) [CommGroup G] [Fintype G] [CommGroup G'] [Fintype G'] (φ : G →* G'),
    Function.Injective φ → (∃ a : ℕ, Fintype.card G' = l ^ a) →
  ∀ (j : C.F →ₐ[Ω] Cm.F) (j' : C'.F →ₐ[Ω] Cm'.F) (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F))
    (ρ' : G' →* (Cm'.F ≃ₐ[Ω] Cm'.F)), Cov C Cm j ρ → Cov C' Cm' j' ρ' →
  ∀ (χ : G →* Ωˣ) (s : ℕ), 1 ≤ s → orderOf χ = l ^ s →
  ∀ (Δm : CoordinateDerivation₂ Cm) (Δm' : CoordinateDerivation₂ Cm'), Δm.t₀ = j Δ.t₀ → Δm'.t₀ = j' Δ'.t₀ → IsAdmissibleClassFunction p Δm ρ (rm l s χ) →
  ∀ (F₂ : Subfield Cm.F) (F₂' : Subfield Cm'.F), IsFormOver₂ Cm L F₂ → IsFormOver₂ Cm' L F₂' →
  ∀ (ks₂ : Cm.F → Ω) (ks₂' : Cm'.F → Ω), IsKodairaSpencerMapAlongForm Δm L F₂ D ks₂ → IsKodairaSpencerMapAlongForm Δm' L F₂' D ks₂' →
    (∀ q ∈ B.LSp (2 • Δ.K₀), ks₂ (j q) = Fintype.card G * ks q) →
    (∀ g : G, ∀ q ∈ B.LSp (2 • Δm.K₀), ks₂ (ρ g q) = ks₂ q) →
    (∀ q ∈ B.LSp (2 • Δ'.K₀), ks₂' (j' q) = Fintype.card G' * ks' q) →
    (∀ g : G', ∀ q ∈ B.LSp (2 • Δm'.K₀), ks₂' (ρ' g q) = ks₂' q) →
  ∀ (A₀ : Δm.FormsWithBoundedPoles 0 →ₗ[Ω] Δm'.FormsWithBoundedPoles 0) (B₀ : Δm'.FormsWithBoundedPoles 0 →ₗ[Ω] Δm.FormsWithBoundedPoles 0),
    IsCartierCompatiblePair p Δm Δm' ρ (ρ'.comp φ) (rm l s χ) A₀ B₀ →
    (∀ (h : Δm.FormsWithBoundedPoles 0) (η : Δm'.FormsWithBoundedPoles 0), ks₂' ((A₀ h : Cm'.F) * η) = -ks₂ ((h : Cm.F) * (B₀ η : Cm.F))) →
  ∀ (ψ : G' →* Ωˣ) (a : ℕ), ¬ l ∣ a → ψ.comp φ = χ ^ a → NVp Δm Δm' φ ρ ρ' A₀ B₀ ψ →
  ∀ (E c' : ℕ) (ψ₁ : G' →* Ωˣ), ψ₁ ^ (p ^ E) = ψ →
  ∀ (D₁ : C.Dv) (D₁' : C'.Dv), Kx j ρ (ψ₁.comp φ) D₁ → Kx j' ρ' ψ₁ D₁' →
    ∃ (A : Δ.FormsWithBoundedPoles (p ^ E • D₁) →ₗ[Ω] C'.F) (B' : Δ'.FormsWithBoundedPoles (-(p ^ E • D₁')) →ₗ[Ω] C.F),
      IsCompatibleDifferentialMapPair p Δ Δ' ks ks' E c' D₁ D₁' A B'

end PadicSections.G.Mv
