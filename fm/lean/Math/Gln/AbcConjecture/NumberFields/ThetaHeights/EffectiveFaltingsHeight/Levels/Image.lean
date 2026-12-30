module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.EffectiveFaltingsHeight.Statements
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ThetaCone.Statement
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaImage.JacobianCone.Statement
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Reduction.IntegralGram
public import Gln.AbcConjecture.NumberFields.ThetaHeights.EffectiveFaltingsHeight.Levels.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.FaltingsHeightExplicit

open Matrix Complex MvPolynomial

variable {g M : ℕ}

def HermiteProductBoundWith (C : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < C g ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ ∏ i, intGram Y U i i ≤ C g * Y.det

def hermiteConstant (g : ℕ) : ℝ :=
  (4 / 3 : ℝ) ^ (g * (g - 1) / 2)

def HermiteProductBound : Prop :=
  HermiteProductBoundWith hermiteConstant

def MinkowskiReductionWith (c : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < c g ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      let Y' := (U.map (Int.cast : ℤ → ℝ))ᵀ * Y * U.map (Int.cast : ℤ → ℝ)
      (∀ i j, i ≤ j → Y' i i ≤ Y' j j) ∧ (∀ i j, i < j → 2 * |Y' i j| ≤ Y' i i) ∧
        ∀ m : Fin g → ℝ, c g * ∑ i, Y' i i * m i ^ 2 ≤ m ⬝ᵥ Y' *ᵥ m

def minkowskiConstant (C : ℕ → ℝ) (g : ℕ) : ℝ :=
  1 / (C g * (g.factorial * g + 1))

def MinkowskiReductionWithOf : Prop :=
  ∀ C : ℕ → ℝ, HermiteProductBoundWith C → MinkowskiReductionWith (minkowskiConstant C)

def SiegelReductionWithOf : Prop :=
  ∀ c : ℕ → ℝ, SymplecticActionSiegel → MinkowskiReductionWith c → ImagDetMaximum →
    SiegelReductionWith fun g => min (c g) (1 / 2)

def frameJacobianSeries (g : ℕ) (c : ℝ) : ℝ :=
  ∑' m : Fin g → ℤ, (∑ i, (m i : ℝ) ^ 2) *
    Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (m i : ℝ) ^ 2))

def frameJacobianLevel (g : ℕ) (c : ℝ) : ℕ :=
  ⌊4 * g / c ^ 2 + 4 * (Fintype.card (Option (SiegelIndex g)) + 1) *
    ((2 * g + 3) * (2 * Real.exp (Real.pi * c ^ 2 / 2) / (Real.pi * c ^ 2 / 2) ^ 2) *
      frameJacobianSeries g c) + 1⌋₊ + 1

def FrameJacobianNonvanishingReducedWith (M₁ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, M₁ g c ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsReducedPoint c τ →
      ∃ f : Frame g M, frameJacobian M τ f ≠ 0

def FrameJacobianNonvanishingReducedExplicit : Prop :=
  FrameJacobianNonvanishingReducedWith frameJacobianLevel

def FrameJacobianNonvanishingWith (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ f : Frame g M, frameJacobian M τ f ≠ 0

def FrameJacobianNonvanishingWithOf : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), SymplecticActionSiegel → SiegelReductionWith c →
    FrameJacobianNonvanishingReducedWith M₁ → FrameJacobianTransport →
      FrameJacobianNonvanishingWith fun g => 2 * max (M₁ g (c g)) 1

def chiDecaySeries (g : ℕ) (c : ℝ) : ℝ :=
  ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 4 * ∑ i, (n i : ℝ) ^ 2))

def chiDecayLevel (g : ℕ) (c : ℝ) : ℕ :=
  ⌊2 * chiDecaySeries g c / (Real.pi * c ^ 2 / 4)⌋₊ + 2

def ChiDecayReducedWith (M₁ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, M₁ g c ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsReducedPoint c τ →
      (∃ c' : Characteristic g M, δ ≤ ‖thetaConstant M τ c'‖) ∧
      (∀ c' : Characteristic g M, ‖thetaConstant M τ c'‖ ≤ C) ∧
      ∀ T : Finset (Characteristic g M), IsQuarterTransversal M T →
        ‖eval (thetaVector M τ) (chiProduct T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def ChiDecayReducedExplicit : Prop :=
  ChiDecayReducedWith chiDecayLevel

def ThetaConeClosedOffWith (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ closure (thetaCone g M),
      (∃ T : Finset (Characteristic g M), IsQuarterTransversal M T ∧ eval x (chiProduct T) ≠ 0) →
        x ∈ thetaCone g M

def ThetaConeClosedOffWithOf : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), SymplecticActionSiegel → SiegelReductionWith c →
    ThetaFunctionTransformation → ThetaConstantSmooth → ChiDecayReducedWith M₁ →
      ThetaConeClosedOffWith fun g => 2 * max (M₁ g (c g)) 1

def ThetaConeImageWith (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ zeroLocus ℂ (thetaConeIdeal g M),
      (∃ T : Finset (Characteristic g M), IsQuarterTransversal M T ∧ eval x (chiProduct T) ≠ 0) →
        x ∈ thetaCone g M

def ThetaConeImageWithOf : Prop :=
  ∀ L₁ L₂ : ℕ → ℕ, ThetaConeIdealPrime → ThetaConeTrdegBound → FrameJacobianNonvanishingWith L₁ →
    ThetaConstantSmooth → ThetaConeClosedOffWith L₂ → GraphPresentationExists →
      ZeroLocusClosureOffDisc → MonicCoverConnected → ImmersionOpenIntoGraph →
        ThetaConeImageWith fun g => L₁ g * L₂ g

def JacobianConeClosedOffWith (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ closure (jacobianCone g M),
      (∃ T : Finset (Characteristic g M), IsQuarterTransversal M T ∧
        eval (fun c => x (Sum.inl c)) (chiProduct T) ≠ 0) → x ∈ jacobianCone g M

def JacobianConeClosedOffWithOf : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), SymplecticActionSiegel → SiegelReductionWith c →
    JacobianModularRoots → ThetaConstantSmooth → FrameJacobianSmooth → ChiDecayReducedWith M₁ →
      JacobianConeClosedOffWith fun g => 2 * (M₁ g (c g) + 1)

def JacobianConeImageWith (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ zeroLocus ℂ (jacobianConeIdeal g M),
      (∃ T : Finset (Characteristic g M), IsQuarterTransversal M T ∧
        eval (fun c => x (Sum.inl c)) (chiProduct T) ≠ 0) → x ∈ jacobianCone g M

def JacobianConeImageWithOf : Prop :=
  ∀ L₁ L₂ : ℕ → ℕ, JacobianConeIdealPrime → JacobianConeTrdegBound →
    FrameJacobianNonvanishingWith L₁ → ThetaConstantSmooth → FrameJacobianSmooth →
      JacobianConeClosedOffWith L₂ → GraphPresentationExists → ZeroLocusClosureOffDisc →
        MonicCoverConnected → ImmersionOpenIntoGraph → JacobianConeImageWith fun g => L₁ g * L₂ g

def ThetaJacobianImageWith (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∃ h : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ,
      (∃ τ, Siegel τ ∧ eval (thetaFrameValue M τ) h ≠ 0) ∧
      ∀ x : Characteristic g M ⊕ Frame g M → ℂ,
        (∀ G : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ,
          (∀ τ, Siegel τ → eval (thetaFrameValue M τ) G = 0) → eval x G = 0) →
        eval x h ≠ 0 → ∃ τ, Siegel τ ∧ ∃ s : ℂ,
          x = Sum.elim (fun c => s * thetaConstant M τ c)
            (fun f => s ^ frameDegree g * frameJacobian M τ f)

def ThetaJacobianImageWithOf : Prop :=
  ∀ L : ℕ → ℕ, JacobianConeImageWith L → ThetaChiNonvanishing →
    ThetaJacobianImageWith fun g => 4 * L g

def ProductCoeffDominanceWith (K : ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    IsReducedPoint c τ → ∀ κ : ℝ, K g c ≤ κ → ∀ ρ : Fin g → ℝ, (∀ j, |ρ j| ≤ 1 / (2 * κ)) →
      Summable (fun d : Fin g → ℤ => Real.exp (-(Real.pi * κ *
        ((fun j => (d j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d j : ℝ) + ρ j)))) ∧
      2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, Real.exp (-(Real.pi * κ *
        ((fun j => (d.1 j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d.1 j : ℝ) + ρ j))) <
        Real.exp (-(Real.pi * κ * (ρ ⬝ᵥ τ.map Complex.im *ᵥ ρ)))

def productDominanceBound (g : ℕ) (c : ℝ) : ℝ :=
  (2 * g + 1) / c ^ 2

def ProductCoeffDominanceExplicit : Prop :=
  ProductCoeffDominanceWith productDominanceBound

def ProductsSpanReducedWith (N₀ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ a b : ℕ, N₀ g c ≤ a → N₀ g c ≤ b →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsReducedPoint c τ →
      ∀ F : (Fin g → ℂ) → ℂ, IsLevelTheta (a + b) τ F → F ∈ productSpan a b τ

def ProductsSpanReducedWithOf : Prop :=
  ∀ K : ℕ → ℝ → ℝ, LevelThetaMem → LevelThetaSpan → LevelThetaProduct →
    ProductCoeffDominanceWith K → ProductsSpanReducedWith fun g c => ⌈2 * K g c⌉₊ + 1

def ThetaProductsSpanWith (N₀ : ℕ → ℕ) : Prop :=
  ∀ g a b : ℕ, N₀ g ≤ a → N₀ g ≤ b → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ F : (Fin g → ℂ) → ℂ, IsLevelTheta (a + b) τ F → F ∈ productSpan a b τ

def ThetaProductsSpanWithOf : Prop :=
  ∀ (c : ℕ → ℝ) (N₀ : ℕ → ℝ → ℕ), SymplecticActionSiegel → SiegelReductionWith c →
    ProductsSpanReducedWith N₀ → LevelThetaTransport →
      ThetaProductsSpanWith fun g => max (N₀ g (c g)) 1

end AbcNumberFields.ThetaHeights.FaltingsHeightExplicit
