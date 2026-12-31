module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.EffectiveFaltingsHeight.Statements
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.ChartCovers
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Bicone.Statement
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ThetaCone.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.FaltingsHeightExplicit

open MvPolynomial Matrix

def WronskianSingleValuedAt (g M : ℕ) : Prop :=
  ∀ (I : Option (Fin g) → Characteristic g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
    (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), Siegel τ₁ → Siegel τ₂ →
    biconeScaled M τ₁ z₁ s₁ t₁ = biconeScaled M τ₂ z₂ s₂ t₂ →
    s₁ ^ 2 * t₁ ^ (g + 1) * zJacobian M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * zJacobian M τ₂ z₂ I

def WronskianContinuousOnBiconeAt (g M : ℕ) : Prop :=
  ∀ I : Option (Fin g) → Characteristic g M, ContinuousOn (biconeWronskian M I) (biconeGoodSet g M)

def GraphPresentationAtPointAt (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel τ →
    (∃ c, thetaFunction M τ z₀ c ≠ 0) →
    ∃ (d : ℕ) (𝒢 : GraphData (Characteristic g M ⊕ Characteristic g M) d)
      (h : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ),
      𝒢.IsPresentation (thetaBiconeIdeal g M) h ∧
      (∀ x ∈ zeroLocus ℂ (thetaBiconeIdeal g M), eval x h ≠ 0 → x ∈ biconeGoodSet g M) ∧
      eval (𝒢.coords (biconeValue M τ z₀)) 𝒢.disc ≠ 0

def CanonicalFunctionRationalAt (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (I : Option (Fin g) → Characteristic g M) (b : Characteristic g M),
      thetaConstant M τ b ≠ 0 → (∃ z, zJacobian M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) (d e : ℕ),
        IsBihomogeneous A d e ∧ IsBihomogeneous B d e ∧ IsCanonicalIdentity M I b A B ∧
          ∃ z, eval (biconeValue M τ z) B ≠ 0 ∧ zJacobian M τ z I ≠ 0

def CanonicalIdentityExistsAt (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (I : Option (Fin g) → Characteristic g M) (b : Characteristic g M),
      thetaConstant M τ b ≠ 0 → (∃ z, zJacobian M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) (d e : ℕ),
        (∀ m, A.coeff m ∈ levelCyclotomicField M) ∧ (∀ m, B.coeff m ∈ levelCyclotomicField M) ∧
        IsBihomogeneous A d e ∧ IsBihomogeneous B d e ∧ IsCanonicalIdentity M I b A B ∧
          ∃ z, eval (biconeValue M τ z) B ≠ 0 ∧ zJacobian M τ z I ≠ 0

def ThetaBiconeImageAt (g M : ℕ) : Prop :=
  ∀ x ∈ zeroLocus ℂ (thetaBiconeIdeal g M),
    (∃ T : Finset (Characteristic g M), IsQuarterTransversal M T ∧
      eval (fun c => x (Sum.inl c)) (chiProduct T) ≠ 0) →
    (∃ c : Characteristic g M, x (Sum.inr c) ≠ 0) → x ∈ thetaBicone g M

def BiconeParametersNearAt (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel τ →
    (∃ c, thetaFunction M τ z₀ c ≠ 0) →
    ∀ ε : ℝ, 0 < ε → ∃ O ∈ nhds (biconeValue M τ z₀),
      ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), Siegel τ' →
        biconeScaled M τ' z s r ∈ O →
        ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), Siegel τ'' ∧
          biconeScaled M τ'' z' s' r' = biconeScaled M τ' z s r ∧
          (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
          ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def FrameJacobianNonvanishingAt (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ f : Frame g M, frameJacobian M τ f ≠ 0

def ZJacobianNonvanishingAt (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → Characteristic g M, zJacobian M τ z I ≠ 0

def SiegelReductionAt (g : ℕ) (c : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, IsReducedPoint c (symplecticAction γ τ)

def SiegelReductionWith (c : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < c g ∧ SiegelReductionAt g (c g)

def UniversalBracketIntegralWith (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → 0 < N g M ∧ UniversalBracketIntegral g M (N g M)

end AbcNumberFields.ThetaHeights.FaltingsHeightExplicit
