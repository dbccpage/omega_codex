module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.EffectiveFaltingsHeight.Statements
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.ProportionalThetaConstants
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Bicone.Statement
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ThetaCone.Statement
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Torus.Statement
public import Gln.AbcConjecture.NumberFields.ThetaHeights.EffectiveFaltingsHeight.Levels.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.FaltingsHeightExplicit

open MvPolynomial Matrix

variable {g M : ℕ}

def ThetaBiconeClosedOffAt (g M : ℕ) : Prop :=
  ∀ x ∈ closure (thetaBicone g M),
    (∃ T : Finset (Characteristic g M), IsQuarterTransversal M T ∧
      eval (fun c => x (Sum.inl c)) (chiProduct T) ≠ 0) →
    (∃ c : Characteristic g M, x (Sum.inr c) ≠ 0) → x ∈ thetaBicone g M

def ZJacobianNonvanishingReducedAt (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsReducedPoint c τ →
    ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → Characteristic g M, zJacobian M τ z I ≠ 0

def ChiDecayReducedAt (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsReducedPoint c τ →
      (∃ c' : Characteristic g M, δ ≤ ‖thetaConstant M τ c'‖) ∧
      (∀ c' : Characteristic g M, ‖thetaConstant M τ c'‖ ≤ C) ∧
      ∀ T : Finset (Characteristic g M), IsQuarterTransversal M T →
        ‖eval (thetaVector M τ) (chiProduct T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def TorsionValuesGiveImageAt (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ → Siegel τ' →
    (∀ p q, ThetaProportional 2 τ τ' (torsionPoint τ M p q) (torsionPoint τ' M p q)) →
      ∀ z, ∃ z', ThetaProportional 2 τ τ' z z'

def NullMapCongruentAt (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ → Siegel τ' → NullProportional M τ τ' →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      CongruentOne (M * 2) γ ∧ τ' = siegelAction γ τ

def ProportionalThetaNullsSameImageAt (g M : ℕ) : Prop :=
  ∀ τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ, Siegel τ₁ → Siegel τ₂ → NullProportional M τ₁ τ₂ →
    ∀ z, ∃ z', ThetaProportional M τ₁ τ₂ z z'

def ThetaImageCutOutTwoWith (k : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < k g ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ y : Characteristic g 2 → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (Characteristic g 2) ℂ, G.IsHomogeneous (k g) →
        (∀ z, eval (thetaFunctionVector 2 τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • thetaFunctionVector 2 τ z

def ThetaTorsionDenseEvenWith (m : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g N k : ℕ, 0 < N → 2 ∣ N → 0 < k → 0 < m g N k ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (Characteristic g N) ℂ), Siegel τ →
      G.IsHomogeneous k →
      (∀ p q, eval (thetaFunctionVector N τ (torsionPoint τ (m g N k) p q)) G = 0) →
        ∀ z, eval (thetaFunctionVector N τ z) G = 0

def ThetaFunctionCongruenceTransformationWith (K : ℕ → ℕ → ℕ) : Prop :=
  ∀ g N : ℕ, 2 ≤ N → 0 < K g N ∧ ∀ M : ℕ, 0 < M → K g N ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      CongruentOne (M * N) γ → ∃ ε : Characteristic g M → ℂ,
        (∀ c c', SameClass M N c c' → ε c = ε c') ∧
        ∀ τ, Siegel τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, thetaFunction M (siegelAction γ τ) (A *ᵥ z) c = h z * ε c * thetaFunction M τ z c

def ThetaBiconeImageWith (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → ThetaBiconeImageAt g M

def ProportionalThetaNullsSameImageWith (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → ProportionalThetaNullsSameImageAt g M

def ConjugateThetaWith (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → ConjugateThetaAt g M hM

def biconeLevel (L B B' : ℕ → ℕ) (g : ℕ) : ℕ :=
  L g * (2 * max (B g) 1) * (4 * max (B' g) 1)

def sameImageLevel (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ) (g : ℕ) : ℕ :=
  Nat.lcm (2 * m g 2 (k g)) (K g 2)

def conjugateLevel (L L' : ℕ → ℕ) (g : ℕ) : ℕ :=
  2 * Nat.lcm 4 (Nat.lcm (L g) (L' g))

def ThetaFunctionCongruenceExplicit : Prop :=
  ThetaFunctionCongruenceTransformationWith fun _ N => 2 * N

def ProportionalThetaNullsSameImageOfAt : Prop :=
  ThetaNullsGiveTorsionValues → ThetaVectorNonzeroEven → TorusMapAffineLiftTwo →
    ThetaMapInjectiveTwo → AffineTorusMapSymplecticTwo → NullClassNonzeroTwo →
    ∀ (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ), ThetaImageCutOutTwoWith k →
      ThetaTorsionDenseEvenWith m → ThetaFunctionCongruenceTransformationWith K →
      ∀ g M : ℕ, 0 < M → 2 * m g 2 (k g) ∣ M → K g 2 ∣ M → ProportionalThetaNullsSameImageAt g M

def ZJacobianNonvanishingOfAt : Prop :=
  SymplecticActionSiegel → ThetaFunctionTransformation → ThetaFunctionSmooth →
    ∀ (g : ℕ) (c : ℝ) (B : ℕ), 0 < c → SiegelReductionAt g c →
      (∀ M : ℕ, B ≤ M → ZJacobianNonvanishingReducedAt g c M) →
      ∀ M : ℕ, 0 < M → 2 * max B 1 ∣ M → ZJacobianNonvanishingAt g M

def ThetaBiconeClosedOffOfAt : Prop :=
  SymplecticActionSiegel → ThetaFunctionTransformation → ThetaFunctionSmooth →
    HalfPeriodsNoCommonZero →
    ∀ (g : ℕ) (c : ℝ) (B : ℕ), 0 < c → SiegelReductionAt g c →
      (∀ M : ℕ, B ≤ M → ChiDecayReducedAt g c M) →
      ∀ M : ℕ, 0 < M → 4 * max B 1 ∣ M → ThetaBiconeClosedOffAt g M

def ThetaBiconeImageOfAt : Prop :=
  ThetaBiconeIdealPrime → ThetaBiconeTrdegBound → ThetaConstantSmooth → ThetaFunctionSmooth →
    GraphPresentationExists → ZeroLocusClosureOffDisc → MonicCoverConnected →
    ImmersionOpenIntoGraph →
    ∀ g M : ℕ, 0 < M → FrameJacobianNonvanishingAt g M → ZJacobianNonvanishingAt g M →
      ThetaBiconeClosedOffAt g M → ThetaBiconeImageAt g M

def ConjugateFibrePointOfAt : Prop :=
  ThetaChiNonvanishing → TwistTransversal → ThetaVectorNonzeroEven → TwistScalarFacts →
    ∀ (g M : ℕ) (hM : 0 < M), 4 ∣ M → ThetaBiconeImageAt g M → ProportionalThetaNullsSameImageAt g M →
      ConjugateBiconeZero g M hM → ConjugateFibrePoint g M hM

def ThetaBiconeImageWithOf : Prop :=
  ZJacobianNonvanishingOfAt → ThetaBiconeClosedOffOfAt → ThetaBiconeImageOfAt →
  ThetaBiconeTrdegBound →
    ∀ (L B B' : ℕ → ℕ) (c : ℕ → ℝ),
      (∀ g, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → FrameJacobianNonvanishingAt g M) →
      SiegelReductionWith c →
      (∀ g M : ℕ, B g ≤ M → ZJacobianNonvanishingReducedAt g (c g) M) →
      (∀ g M : ℕ, B' g ≤ M → ChiDecayReducedAt g (c g) M) →
      ThetaBiconeImageWith (biconeLevel L B B')

def ConjugateThetaWithOf : Prop :=
  ConjugateFibrePointOfAt → TwistedRelationsPrime → TwistedRelationsTrdeg → ThetaVectorNonzeroEven →
    ∀ L L' : ℕ → ℕ, ThetaBiconeImageWith L → ProportionalThetaNullsSameImageWith L' →
      ConjugateThetaWith (conjugateLevel L L')

end AbcNumberFields.ThetaHeights.FaltingsHeightExplicit
