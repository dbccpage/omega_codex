import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section W

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def Kx {C Cm : Cv k Ω} (j : C.F →ₐ[Ω] Cm.F) {G : Type} [Group G] (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F))
    (χ : G →* Ωˣ) (D : C.Dv) : Prop :=
  ∃ (y : Cm.F) (Dy : Cm.Dv), y ≠ 0 ∧ PadicSections.G.Mv.IsCharacterEigenvector ρ χ y ∧ B.IsDivOf Ω Cm.F y Dy ∧ ZarhinThetaJacobians.IsDivisorPullback₂ j D Dy

def rm (l s : ℕ) {G : Type} [Group G] (χ : G →* Ωˣ) (g : G) : ℤ :=
  (if χ g = 1 then (l : ℤ) ^ s else 0) - (if χ g ^ l = 1 then (l : ℤ) ^ (s - 1) else 0)

def EigenfunctionDivisorCondition (p l : ℕ) [Fact l.Prime] (C C' : Cv k Ω) (T₀ T : ThetaVarietyData k Ω) (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) {r : ℕ}
    (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (ι₀ : (Fin (2 * C.g) → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀)
    (c : Fin (r + 1) → ℤ_[l]) (n : ℕ) (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (τ : Finset (Fin (2 * C.g) → ℤ_[l])) :
    Prop :=
  ∃ (G G' : Type) (_ : CommGroup G) (_ : Fintype G) (_ : CommGroup G') (_ : Fintype G')
    (φ : G →* G') (Cm Cm' : Cv k Ω) (j : C.F →ₐ[Ω] Cm.F) (j' : C'.F →ₐ[Ω] Cm'.F)
    (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)) (ρ' : G' →* (Cm'.F ≃ₐ[Ω] Cm'.F)) (χ : G →* Ωˣ) (s : ℕ)
    (v : Fin (2 * C.g) → ℚ_[l]) (X₀ : T₀.M) (P : Cm'.CurvePlace₂) (X : Cm.Dv),
    Function.Injective φ ∧ (∃ a : ℕ, Fintype.card G' = l ^ a) ∧ Cm.IsCurveModelWithThetaCharacteristic ∧ Cm'.IsCurveModelWithThetaCharacteristic ∧ Cov C Cm j ρ ∧
    Cov C' Cm' j' ρ' ∧ 1 ≤ s ∧ orderOf χ = l ^ s ∧
    (∀ t ∈ τ, 1 < ‖(fun i => (t i : ℚ_[l])) ⬝ᵥ v‖) ∧ ZarhinThetaJacobians.cl T₀ X₀ = ι₀ v ∧ Kx j ρ χ (i X₀ : C.Dv) ∧
    (∀ ψ : G' →* Ωˣ, ∃ (v' : Fin (2 * C.g) → ℚ_[l]) (A : T.M) (D' : C'.Dv) (X' : T₀.M),
      ZarhinThetaJacobians.cl T A = cv ι ι₀ c v' ∧ HasThetaPullbackDatum C' T π' A D' ∧ Kx j' ρ' ψ D' ∧ ZarhinThetaJacobians.cl T₀ X' = ι₀ (n • v') ∧
      Kx j ρ (ψ.comp φ) (i X' : C.Dv)) ∧
    Cm'.IsGenericPointOver (k0 k k Ω) P ∧ Cor k Cm P ρ (ρ'.comp φ) (rm l s χ) X

end W

def FPr : Prop :=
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
    PrD k p Δ Δ' T πY π' ks ks'

def FMo : Prop :=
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
  T8 T p ((r + 1) * C.g) (k0 k k Ω) → TorsionZeroCountBound T p ((r + 1) * C.g) (k0 k k Ω) → IsNonHyperellipticGenusGeThree C → IsNonzeroBicanonicalFunctional k Δ ks → MoC C'

def TwistedCurveStatement : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C' Cm' C₁ : Cv k Ω, C'.IsCurveModel → Cm'.IsCurveModel → C₁.IsCurveModel →
  ∀ (G : Type) [Group G] (j' : C'.F →ₐ[Ω] Cm'.F) (ρ' : G →* (Cm'.F ≃ₐ[Ω] Cm'.F)), Cov C' Cm' j' ρ' →
  ∀ (i : ℕ) (j₁ : Cm'.F →ₐ[Ω] C₁.F), IsFrobeniusTwistMap k p i Cm' C₁ j₁ →
    ∃ (C₂ : Cv k Ω) (j₂ : C'.F →ₐ[Ω] C₂.F) (j₃ : C₂.F →ₐ[Ω] C₁.F) (ρ₁ : G →* (C₁.F ≃ₐ[Ω] C₁.F)),
      C₂.IsCurveModel ∧ IsFrobeniusTwistMap k p i C' C₂ j₂ ∧ Cov C₂ C₁ j₃ ρ₁ ∧ ∀ (g : G) (x : Cm'.F), ρ₁ g (j₁ x) = j₁ (ρ' g x)

def PadicModuleTowerStatement : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (r : ℕ), 3 ≤ r →
  ∀ (Y Z : ℕ → Type) [∀ m, AddCommGroup (Y m)] [∀ m, Module ℤ_[l] (Y m)] [∀ m, Module.Free ℤ_[l] (Y m)]
    [∀ m, Module.Finite ℤ_[l] (Y m)] [∀ m, AddCommGroup (Z m)] [∀ m, Module ℤ_[l] (Z m)]
    [∀ m, Module.Free ℤ_[l] (Z m)] [∀ m, Module.Finite ℤ_[l] (Z m)]
    (α : ∀ m, Multiplicative (Fin r → ℤ_[l]) →* Module.End ℤ_[l] (Y m))
    (β : ∀ m, Multiplicative (Fin r → ℤ_[l]) →* Module.End ℤ_[l] (Z m))
    (ν : ∀ m, Y m →ₗ[ℤ_[l]] Z m) (py : ∀ m M, Y M →ₗ[ℤ_[l]] Y m) (pz : ∀ m M, Z M →ₗ[ℤ_[l]] Z m)
    (uz : ∀ m M, Z m →ₗ[ℤ_[l]] Z M) (e : ∀ m, Z m →ₗ[ℤ_[l]] Z m →ₗ[ℤ_[l]] ℤ_[l])
    (W' : ∀ m, Submodule ℤ_[l] (Y m)) (W : ∀ m, Submodule ℤ_[l] (Z m))
    (τ : List (Multiplicative (Fin r → ℤ_[l]))),
    (∀ m γ, (∃ γ₀ : Multiplicative (Fin r → ℤ_[l]), γ = γ₀ ^ l ^ m) → α m γ = 1) → (∀ m γ, (∃ γ₀ : Multiplicative (Fin r → ℤ_[l]), γ = γ₀ ^ l ^ m) → β m γ = 1) →
    (∀ m γ, (ν m).comp (α m γ) = (β m γ).comp (ν m)) →
    (∀ m M, m ≤ M → ∀ γ, (py m M).comp (α M γ) = (α m γ).comp (py m M)) →
    (∀ m M, m ≤ M → (ν m).comp (py m M) = (pz m M).comp (ν M)) →
    (∀ m M, m ≤ M → ∀ ℋ : Finset (Multiplicative (Fin r → ℤ_[l])),
      (∀ h ∈ ℋ, ∃ γ₀ : Multiplicative (Fin r → ℤ_[l]), h = γ₀ ^ l ^ m) →
      (∀ γ, (∃ γ₀ : Multiplicative (Fin r → ℤ_[l]), γ = γ₀ ^ l ^ m) → ∃! h, h ∈ ℋ ∧ ∃ γ₁ : Multiplicative (Fin r → ℤ_[l]), h⁻¹ * γ = γ₁ ^ l ^ M) →
      ∀ z, uz m M (pz m M z) = ∑ h ∈ ℋ, β M h z) →
    (∀ m z, (∀ w, e m z w = 0) → z = 0) → (∀ m γ z w, e m (β m γ z) (β m γ w) = e m z w) →
    (∀ m M, m ≤ M → ∀ z w, e m (pz m M z) w = e M z (uz m M w)) →
    (∀ m γ y, α m γ y - y ∈ W' m) → (∀ m γ z, β m γ z - z ∈ W m) →
    (∀ m M, m ≤ M → W' m ≤ (W' M).map (py m M)) → (∀ m M, m ≤ M → W m ≤ (W M).map (pz m M)) →
    (∀ m (y : Y 0), (l : ℤ_[l]) ^ m • y ∈ LinearMap.range (py 0 m)) →
    (∀ (m a : ℕ) (z : Z 0), (∃ w : Z m, uz 0 m z = (l : ℤ_[l]) ^ a • w) →
      ∃ w : Z 0, (l : ℤ_[l]) ^ m • z = (l : ℤ_[l]) ^ a • w) →
    1 ∉ τ → (∀ m, (ν m).comp ((τ.map fun t => α m t - 1).prod) = 0) → ν 0 = 0

end PadicSections.G.Mv
