import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.EigenfunctionDivisors
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

def CartierInjectiveOffSection : Prop :=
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
  ∃ (m₁ : ℕ) (f₁ : T.M → Ω), f₁ ∈ T.Sec (k0 k k Ω) m₁ 0 ∧ 2 ≤ m₁ ∧ f₁ ≠ 0 ∧
    ∀ (x : T.M) (D₁ : C.Dv), f₁ x ≠ 0 → HasThetaPullbackDatum C T πY x D₁ → Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles (p • D₁) : Set C.F)

def OdL : Prop :=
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
  ∀ f₁ : T.M → Ω, (∀ (x : T.M) (D₁ : C.Dv), f₁ x ≠ 0 → HasThetaPullbackDatum C T πY x D₁ →
      Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles (p • D₁) : Set C.F)) →
  ∀ τ₁ : Finset (Fin (2 * C.g) → ℤ_[l]),
    (∀ v : Fin (2 * C.g) → ℚ_[l], (∀ t ∈ τ₁, 1 < ‖(fun i => (t i : ℚ_[l])) ⬝ᵥ v‖) →
      ∀ X : T.M, ZarhinThetaJacobians.cl T X = cv ι ι₀ c v → f₁ X ≠ 0) →
  ∀ (G : Type) [CommGroup G] [Fintype G] (Cm : Cv k Ω) (j : C.F →ₐ[Ω] Cm.F)
    (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)) (χ : G →* Ωˣ) (s : ℕ) (v : Fin (2 * C.g) → ℚ_[l]) (X₀ : T₀.M),
    ¬ p ∣ Fintype.card G → Cm.IsCurveModelWithThetaCharacteristic → Cov C Cm j ρ → 1 ≤ s → orderOf χ = l ^ s →
    (∀ t ∈ τ₁, 1 < ‖(fun i => (t i : ℚ_[l])) ⬝ᵥ v‖) → ZarhinThetaJacobians.cl T₀ X₀ = ι₀ v → Kx j ρ χ (i X₀ : C.Dv) →
  ∀ Δm : CoordinateDerivation₂ Cm, Δm.t₀ = j Δ.t₀ → IsAdmissibleClassFunction p Δm ρ (rm l s χ)

end PadicSections.G.Mv
