import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.EigenfunctionDivisors
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

def CoverMapGenericPoints : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ (T₀ : ThetaVarietyData k Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 k k Ω) T₀ Φ d η i → T₀.IsThetaVariety p k C.g →
  ∀ (r : ℕ) (T : ThetaVarietyData k Ω), T.IsThetaVariety p k ((r + 1) * C.g) →
  ∀ (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀),
    Pw k T₀ T ι pr → PwK k T₀ T ι pr →
  ∀ n : ℕ, n ≠ 0 → ∀ πY : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T,
    (∀ (V : C.CurvePlace₂) (y : T₀.M), (i y : C.Dv) = C.pnt V - C.pnt C.inf → πY V = ι 0 (-(n : ℤ) • ZarhinThetaJacobians.cl T₀ y)) →
    Mor k C T πY ∧ (∃ A : T.M, T.Gen ((r + 1) * C.g) (k0 k k Ω) A) ∧
    ∀ A : T.M, ∃ a₀ : T₀.M, pr 0 (ZarhinThetaJacobians.cl T A) = ZarhinThetaJacobians.cl T₀ a₀ ∧ HasThetaPullbackDatum C T πY A (n • (i a₀ : C.Dv)) ∧
      (T.Gen ((r + 1) * C.g) (k0 k k Ω) A →
        T₀.Gen C.g (k0 k k Ω) a₀ ∧ T₀.Gen C.g (k0 k k Ω) (n • a₀))

def DotProductNormCover : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ (l : ℕ) [Fact l.Prime], l ≠ p → ∀ C C' : Cv k Ω, C.IsCurveModelWithThetaCharacteristic → C'.IsCurveModelWithThetaCharacteristic →
  ∀ (T₀ : ThetaVarietyData k Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 k k Ω) T₀ Φ d η i → T₀.IsThetaVariety p k C.g →
  ∀ (r : ℕ) (T : ThetaVarietyData k Ω), T.IsThetaVariety p k ((r + 1) * C.g) →
  ∀ (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀),
    Pw k T₀ T ι pr → PwK k T₀ T ι pr →
  ∀ (ζ : ℕ → Ω) (ι₀ : (Fin (2 * C.g) → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (Ψ : Matrix (Fin (2 * C.g)) (Fin (2 * C.g)) ℤ_[l]),
    ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ → ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T₀ ζ ι₀ Ψ →
  ∀ (c : Fin (r + 1) → ℤ_[l]) (n : ℕ), c 0 = 1 → n ≠ 0 → Dns k T₀ T ι ι₀ c →
  ∀ π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C' T π' →
    (∀ τ : Finset (Fin (2 * C.g) → ℤ_[l]), 0 ∉ τ → EigenfunctionDivisorCondition p l C C' T₀ T i ι ι₀ c n π' τ) →
  ∀ πY : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T,
    (∀ (V : C.CurvePlace₂) (y : T₀.M), (i y : C.Dv) = C.pnt V - C.pnt C.inf → πY V = ι 0 (-(n : ℤ) • ZarhinThetaJacobians.cl T₀ y)) →
  ∀ (L : Subfield k) (F₁ : Subfield C.F) (Δ : CoordinateDerivation₂ C) (D : Ω → Ω) (ks : C.F → Ω),
    SL p L → IsFormOver₂ C L F₁ → DerOn (iO L) D → IsKodairaSpencerMapAlongForm Δ L F₁ D ks → Jac →
  ∀ (F₁' : Subfield C'.F) (Δ' : CoordinateDerivation₂ C') (ks' : C'.F → Ω), IsFormOver₂ C' L F₁' → IsKodairaSpencerMapAlongForm Δ' L F₁' D ks' →
  ∀ (E c' : ℕ) (τ : Finset (Fin (2 * C.g) → ℤ_[l])), 0 ∉ τ →
    ∃ v : Fin (2 * C.g) → ℚ_[l], (∀ t ∈ τ, 1 < ‖(fun i => (t i : ℚ_[l])) ⬝ᵥ v‖) ∧
      ∀ x : T.M, ZarhinThetaJacobians.cl T x = cv ι ι₀ c v →
        ∃ (D₁ : C.Dv) (D₁' : C'.Dv) (A : Δ.FormsWithBoundedPoles (p ^ E • D₁) →ₗ[Ω] C'.F)
          (B' : Δ'.FormsWithBoundedPoles (-(p ^ E • D₁')) →ₗ[Ω] C.F),
          HasThetaPullbackDatum C T πY x D₁ ∧ HasThetaPullbackDatum C' T π' x D₁' ∧ IsCompatibleDifferentialMapPair p Δ Δ' ks ks' E c' D₁ D₁' A B'

def NonMaximalModulusCover : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ (l : ℕ) [Fact l.Prime], l ≠ p → ∀ C C' : Cv k Ω, C.IsCurveModelWithThetaCharacteristic → C'.IsCurveModelWithThetaCharacteristic →
  ∀ (T₀ : ThetaVarietyData k Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 k k Ω) T₀ Φ d η i → T₀.IsThetaVariety p k C.g →
  ∀ (r : ℕ) (T : ThetaVarietyData k Ω), T.IsThetaVariety p k ((r + 1) * C.g) →
  ∀ (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀),
    Pw k T₀ T ι pr → PwK k T₀ T ι pr →
  ∀ (ζ : ℕ → Ω) (ι₀ : (Fin (2 * C.g) → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (Ψ : Matrix (Fin (2 * C.g)) (Fin (2 * C.g)) ℤ_[l]),
    ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ → ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T₀ ζ ι₀ Ψ →
  ∀ (c : Fin (r + 1) → ℤ_[l]) (n : ℕ), c 0 = 1 → n ≠ 0 → Dns k T₀ T ι ι₀ c →
  ∀ π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C' T π' →
    (∀ τ : Finset (Fin (2 * C.g) → ℤ_[l]), 0 ∉ τ → EigenfunctionDivisorCondition p l C C' T₀ T i ι ι₀ c n π' τ) →
  ∀ πY : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T,
    (∀ (V : C.CurvePlace₂) (y : T₀.M), (i y : C.Dv) = C.pnt V - C.pnt C.inf → πY V = ι 0 (-(n : ℤ) • ZarhinThetaJacobians.cl T₀ y)) →
  ∀ (L : Subfield k) (F₁ : Subfield C.F) (Δ : CoordinateDerivation₂ C) (D : Ω → Ω) (ks : C.F → Ω),
    SL p L → IsFormOver₂ C L F₁ → DerOn (iO L) D → IsKodairaSpencerMapAlongForm Δ L F₁ D ks → Jac →
  T8 T p ((r + 1) * C.g) (k0 k k Ω) → TorsionZeroCountBound T p ((r + 1) * C.g) (k0 k k Ω) → IsNonHyperellipticGenusGeThree C → IsNonzeroBicanonicalFunctional k Δ ks → ¬ MoC C' →
  ∀ (E m : ℕ), 2 ≤ m → ∀ f ∈ T.Sec (k0 k k Ω) m 0, f ≠ 0 →
    ∃ (x : T.M) (D₁ : C.Dv), f x ≠ 0 ∧ HasThetaPullbackDatum C T πY x D₁ ∧ ∃ h' ∈ Δ.FormsWithBoundedPoles (-(p ^ E • D₁)), h' ≠ 0 ∧
      ∀ e ≤ E, ∀ h ∈ Δ.FormsWithBoundedPoles (p ^ E • D₁), ks ((Δ.CartierOperator p)^[e] h * (Δ.CartierOperator p)^[e] h') = 0

end PadicSections.G.Mv
