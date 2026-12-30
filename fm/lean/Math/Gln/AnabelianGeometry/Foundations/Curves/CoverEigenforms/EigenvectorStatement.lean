import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.EigenfunctionDivisors
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

def StableSubspaceHasEigenvector : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (F : Type) [Field F] [Algebra Ω F] (G : Type) [CommGroup G]
    [Fintype G] (ρ : G →* (F ≃ₐ[Ω] F)) (l : ℕ) [Fact l.Prime] (s : ℕ) (χ : G →* Ωˣ),
    ((Fintype.card G : ℕ) : Ω) ≠ 0 → 1 ≤ s → orderOf χ = l ^ s →
  ∀ W : Submodule Ω F, FiniteDimensional Ω W → W ≠ ⊥ → (∀ g, ∀ w ∈ W, ρ g w ∈ W) →
    (∀ w ∈ W, ∑ g : G, rm l s χ g • ρ g w = Fintype.card G • w) →
    ∃ w ∈ W, w ≠ 0 ∧ ∃ a : ℕ, ¬ l ∣ a ∧ ∀ g : G, ρ g w = (((χ ^ (-(a : ℤ))) g : Ωˣ) : Ω) • w

def DivisorCutByEigenfunction : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ (l : ℕ) [Fact l.Prime], l ≠ p → ∀ C : Cv k Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ (T₀ : ThetaVarietyData k Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 k k Ω) T₀ Φ d η i → T₀.IsThetaVariety p k C.g →
  ∀ (r : ℕ) (T : ThetaVarietyData k Ω), T.IsThetaVariety p k ((r + 1) * C.g) →
  ∀ (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀),
    Pw k T₀ T ι pr → PwK k T₀ T ι pr →
  ∀ (ζ : ℕ → Ω) (ι₀ : (Fin (2 * C.g) → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (Ψ : Matrix (Fin (2 * C.g)) (Fin (2 * C.g)) ℤ_[l]),
    ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ → ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T₀ ζ ι₀ Ψ →
  ∀ (c : Fin (r + 1) → ℤ_[l]) (n : ℕ), c 0 = 1 → n ≠ 0 →
  ∀ πY : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T,
    (∀ (V : C.CurvePlace₂) (y : T₀.M), (i y : C.Dv) = C.pnt V - C.pnt C.inf → πY V = ι 0 (-(n : ℤ) • ZarhinThetaJacobians.cl T₀ y)) →
  ∀ Δ : CoordinateDerivation₂ C,
  ∀ (G : Type) [CommGroup G] [Fintype G] (Cm : Cv k Ω) (j : C.F →ₐ[Ω] Cm.F)
    (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)) (χ : G →* Ωˣ) (s : ℕ) (v : Fin (2 * C.g) → ℚ_[l]) (X₀ : T₀.M),
    ¬ p ∣ Fintype.card G → Cm.IsCurveModelWithThetaCharacteristic → Cov C Cm j ρ → 1 ≤ s → orderOf χ = l ^ s →
    ZarhinThetaJacobians.cl T₀ X₀ = ι₀ v → Kx j ρ χ (i X₀ : C.Dv) →
  ∀ (a E : ℕ), ¬ l ∣ a → ∀ a₀ : T₀.M,
    ZarhinThetaJacobians.cl T₀ a₀ = ι₀ (((a : ℚ_[l]) * ((p : ℚ_[l]) ^ E)⁻¹ * ((n : ℚ_[l]))⁻¹) • v) →
    ∃ χ₁ : G →* Ωˣ, χ₁ ^ (p ^ E) = χ ^ a ∧ Kx j ρ χ₁ (n • (i a₀ : C.Dv))

end PadicSections.G.Mv
