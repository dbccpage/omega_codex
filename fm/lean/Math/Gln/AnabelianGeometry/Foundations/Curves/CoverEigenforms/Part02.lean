import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.EigenfunctionDivisors
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

def CartierStableSubspaceExists : Prop :=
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
  ∀ C' : Cv k Ω, C'.IsCurveModelWithThetaCharacteristic →
  ∀ (L : Subfield k) (F₁ : Subfield C.F) (D : Ω → Ω) (ks : C.F → Ω),
    SL p L → IsFormOver₂ C L F₁ → DerOn (iO L) D → IsKodairaSpencerMapAlongForm Δ L F₁ D ks → Jac → ¬ MoC C' →
  ∀ (G G' : Type) [CommGroup G] [Fintype G] [CommGroup G'] [Fintype G']
    (φ : G →* G') (Cm Cm' : Cv k Ω) (j : C.F →ₐ[Ω] Cm.F) (j' : C'.F →ₐ[Ω] Cm'.F)
    (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)) (ρ' : G' →* (Cm'.F ≃ₐ[Ω] Cm'.F)) (χ : G →* Ωˣ) (s : ℕ)
    (v : Fin (2 * C.g) → ℚ_[l]) (X₀ : T₀.M) (P : Cm'.CurvePlace₂) (X : Cm.Dv),
    Function.Injective φ → (∃ a : ℕ, Fintype.card G' = l ^ a) → Cm.IsCurveModelWithThetaCharacteristic → Cm'.IsCurveModelWithThetaCharacteristic → Cov C Cm j ρ →
    Cov C' Cm' j' ρ' → 1 ≤ s → orderOf χ = l ^ s → ZarhinThetaJacobians.cl T₀ X₀ = ι₀ v → Kx j ρ χ (i X₀ : C.Dv) →
    Cm'.IsGenericPointOver (k0 k k Ω) P → Cor k Cm P ρ (ρ'.comp φ) (rm l s χ) X →
  ∀ Δm : CoordinateDerivation₂ Cm, Δm.t₀ = j Δ.t₀ → IsAdmissibleClassFunction p Δm ρ (rm l s χ) →
  ∀ F₂ : Subfield Cm.F, IsFormOver₂ Cm L F₂ →
  ∃ W : Submodule Ω Cm.F, W ≤ Δm.FormsWithBoundedPoles 0 ∧ W ≠ ⊥ ∧ (∀ g, ∀ w ∈ W, Δm.sh (ρ g) w ∈ W) ∧
    (∀ w ∈ W, Δm.CartierOperator p w ∈ W) ∧ (∀ w ∈ W, Δm.eh ρ (rm l s χ) w = Fintype.card G • w) ∧
    ∀ ks₂ : Cm.F → Ω, IsKodairaSpencerMapAlongForm Δm L F₂ D ks₂ → ∀ h ∈ Δm.FormsWithBoundedPoles 0, ∀ w ∈ W, ks₂ (h * w) = 0

def StableSubspaceCoverConsequence : Prop :=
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
  ∀ (L : Subfield k) (F₁ : Subfield C.F) (D : Ω → Ω) (ks : C.F → Ω),
    SL p L → IsFormOver₂ C L F₁ → DerOn (iO L) D → IsKodairaSpencerMapAlongForm Δ L F₁ D ks → Jac →
  ∀ (G : Type) [CommGroup G] [Fintype G] (Cm : Cv k Ω) (j : C.F →ₐ[Ω] Cm.F)
    (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)) (χ : G →* Ωˣ) (s : ℕ) (v : Fin (2 * C.g) → ℚ_[l]) (X₀ : T₀.M),
    ¬ p ∣ Fintype.card G → Cm.IsCurveModelWithThetaCharacteristic → Cov C Cm j ρ → 1 ≤ s → orderOf χ = l ^ s →
    ZarhinThetaJacobians.cl T₀ X₀ = ι₀ v → Kx j ρ χ (i X₀ : C.Dv) →
  ∀ Δm : CoordinateDerivation₂ Cm, Δm.t₀ = j Δ.t₀ → IsAdmissibleClassFunction p Δm ρ (rm l s χ) →
  ∀ F₂ : Subfield Cm.F, IsFormOver₂ Cm L F₂ →
    (∀ ks₂ : Cm.F → Ω, IsKodairaSpencerMapAlongForm Δm L F₂ D ks₂ → ∀ q ∈ B.LSp (2 • Δ.K₀), ks₂ (j q) = Fintype.card G * ks q) →
  ∀ W : Submodule Ω Cm.F, W ≤ Δm.FormsWithBoundedPoles 0 → W ≠ ⊥ → (∀ g, ∀ w ∈ W, Δm.sh (ρ g) w ∈ W) →
    (∀ w ∈ W, Δm.CartierOperator p w ∈ W) → (∀ w ∈ W, Δm.eh ρ (rm l s χ) w = Fintype.card G • w) →
    (∀ ks₂ : Cm.F → Ω, IsKodairaSpencerMapAlongForm Δm L F₂ D ks₂ → ∀ h ∈ Δm.FormsWithBoundedPoles 0, ∀ w ∈ W, ks₂ (h * w) = 0) →
  ∀ E : ℕ, ∃ a : ℕ, ¬ l ∣ a ∧ ∀ x : T.M,
    ZarhinThetaJacobians.cl T x = cv ι ι₀ c (((a : ℚ_[l]) * ((p : ℚ_[l]) ^ E)⁻¹ * ((n : ℚ_[l]))⁻¹) • v) →
    ∃ D₁ : C.Dv, HasThetaPullbackDatum C T πY x D₁ ∧ ∃ h' ∈ Δ.FormsWithBoundedPoles (-(p ^ E • D₁)), h' ≠ 0 ∧
      ∀ e ≤ E, ∀ h ∈ Δ.FormsWithBoundedPoles (p ^ E • D₁), ks ((Δ.CartierOperator p)^[e] h * (Δ.CartierOperator p)^[e] h') = 0

end PadicSections.G.Mv
