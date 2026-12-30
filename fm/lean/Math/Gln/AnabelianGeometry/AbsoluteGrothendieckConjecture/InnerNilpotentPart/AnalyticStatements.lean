import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Statement

namespace AbsoluteGrothendieck.InnerNilpotentPart
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def HasTateGaussNormLe {h : ℕ} (k : ℕ) (f : MvPowerSeries (Fin h) ℂ_[p]) (C : ℝ) : Prop :=
  f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) ∧ polyradiusGaussNorm (fun _ => torsionPointRadius p k) f ≤ C
def IsTorsionGridPoint {h : ℕ} (k : ℕ) (ζ : Fin h → ℂ_[p]) : Prop := ∀ m : Fin h, ζ m ^ (p ^ k) = 1

def TaylorSeriesAtTorsionPoint : Prop := ∀ (h k : ℕ) (z y : Fin h → ℂ_[p]), isLevelTorsionPoint p k z →
    ∃ τ : tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) →+* PowerSeries ℂ_[p],
      ∀ (f : tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) (n : ℕ), PowerSeries.coeff n (τ f) =
        evalCpPowerSeries p z ((directionalDerivation p y)^[n] (f : MvPowerSeries (Fin h) ℂ_[p])) / (n.factorial : ℂ_[p])
def PowerSeriesDivisionStep : Prop := ∀ (h j : ℕ) (y : Fin h → ℂ_[p]), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (k : ℕ) (f : MvPowerSeries (Fin h) ℂ_[p]) (B : ℝ), HasTateGaussNormLe p k f B →
    (∀ (y' z : Fin h → ℂ_[p]) (m : ℕ), isLevelTorsionPoint p k z → m < j → evalCpPowerSeries p z ((directionalDerivation p y')^[m] f) = 0) →
    ∃ c : (Fin h → ZMod (p ^ k)) → ℂ_[p], (∀ a, ‖c a‖ ≤ C * ((p : ℝ)⁻¹) ^ (j * k) * B) ∧
      ∀ z : Fin h → ℂ_[p], isLevelTorsionPoint p k z →
        evalCpPowerSeries p z ((directionalDerivation p y)^[j] f) = groupRingEvalAtRoots p c fun m => 1 + z m
def LogarithmProperties : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (h k : ℕ) (j : Fin h), HasTateGaussNormLe p k (logOneAddXPadicComplex p j) (C * (p : ℝ) ^ k) ∧
    (∀ z : Fin h → ℂ_[p], isLevelTorsionPoint p k z → evalCpPowerSeries p z (logOneAddXPadicComplex p j) = 0) ∧
    ∀ y : Fin h → ℂ_[p], directionalDerivation p y (logOneAddXPadicComplex p j) = MvPowerSeries.C (y j)
def LiftExists : Prop := ∀ (h k : ℕ) (c : (Fin h → ZMod (p ^ k)) → ℂ_[p]) (B : ℝ), (∀ a, ‖c a‖ ≤ B) →
    ∃ f : MvPowerSeries (Fin h) ℂ_[p], HasTateGaussNormLe p k f B ∧
      ∀ z : Fin h → ℂ_[p], isLevelTorsionPoint p k z → evalCpPowerSeries p z f = groupRingEvalAtRoots p c fun m => 1 + z m
def GaussNormAlgebraBounds : Prop := ∀ (h k : ℕ),
    (∀ (f g : MvPowerSeries (Fin h) ℂ_[p]) (B : ℝ), HasTateGaussNormLe p k f B → HasTateGaussNormLe p k g B → HasTateGaussNormLe p k (f + g) B ∧ HasTateGaussNormLe p k (f - g) B) ∧
    (∀ (f g : MvPowerSeries (Fin h) ℂ_[p]) (B B' : ℝ), HasTateGaussNormLe p k f B → HasTateGaussNormLe p k g B' → HasTateGaussNormLe p k (f * g) (B * B')) ∧
    (∀ a : ℂ_[p], HasTateGaussNormLe p k (MvPowerSeries.C a : MvPowerSeries (Fin h) ℂ_[p]) ‖a‖) ∧
    ∀ (R m : ℕ) (M : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin h) ℂ_[p])) (u v : Fin R → MvPowerSeries (Fin h) ℂ_[p])
      (a b c : ℝ), (∀ i j, HasTateGaussNormLe p k (M i j) a) → (∀ i, HasTateGaussNormLe p k (u i) b) → (∀ i, HasTateGaussNormLe p k (v i) c) → 0 ≤ a → 0 ≤ b → 0 ≤ c →
      ∀ I J : Finset (Fin R), HasTateGaussNormLe p k (sortedMinor (m + 1) (M + vecMulVec u v) I J) (max (a ^ (m + 1)) (a ^ m * (b * c)))

def ProportionalGridVectorIsMultiple : Prop := ∀ (h : ℕ) (s : Fin h → ℂ_[p]) (π : Equiv.Perm (Fin h)), (∀ i, s i ≠ 0) → 0 < h → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (k : ℕ) (q : Fin h → Fin h → ZMod (p ^ k)) (b : Fin h → (Fin h → ZMod (p ^ k)) → ℂ_[p]) (B : ℝ),
    (∀ i a, ‖b i a‖ ≤ B) → (∀ i, ∑ a, b i a = 0) →
    (∀ ζ : Fin h → ℂ_[p], IsTorsionGridPoint p k ζ → ∀ i j,
      contractionCoeffAtRoots p s q π i ζ * groupRingEvalAtRoots p (b j) ζ = contractionCoeffAtRoots p s q π j ζ * groupRingEvalAtRoots p (b i) ζ) →
    ∃ β : (Fin h → ZMod (p ^ k)) → ℂ_[p], (∀ a, ‖β a‖ ≤ C * B) ∧
      ∀ ζ : Fin h → ℂ_[p], IsTorsionGridPoint p k ζ → ∀ i, groupRingEvalAtRoots p (b i) ζ = groupRingEvalAtRoots p β ζ * contractionCoeffAtRoots p s q π i ζ
def AugmentationIdealGenerators : Prop := ∀ (h : ℕ) (s : Fin h → ℂ_[p]) (π : Equiv.Perm (Fin h)), (∀ i, s i ≠ 0) → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (k : ℕ) (q : Fin h → Fin h → ZMod (p ^ k)) (μ : (Fin h → ZMod (p ^ k)) → ℂ_[p]) (B : ℝ), (∀ a, ‖μ a‖ ≤ B) →
    ∃ γ : Fin h → (Fin h → ZMod (p ^ k)) → ℂ_[p], (∀ i a, ‖γ i a‖ ≤ C * B) ∧
      ∀ ζ : Fin h → ℂ_[p], IsTorsionGridPoint p k ζ → groupRingEvalAtRoots p μ ζ - ∑ a, μ a = ∑ i, groupRingEvalAtRoots p (γ i) ζ * contractionCoeffAtRoots p s q π i ζ
def AdjacentLevelsCloseAtOne : Prop := ∀ (h k : ℕ) (c : (Fin h → ZMod (p ^ k)) → ℂ_[p]) (c' : (Fin h → ZMod (p ^ (k + 1))) → ℂ_[p])
    (B : ℝ), (∀ a, ‖c a‖ ≤ B) → (∀ a, ‖c' a‖ ≤ B) →
    (∀ ζ : Fin h → ℂ_[p], IsTorsionGridPoint p k ζ → ζ ≠ 1 → groupRingEvalAtRoots p c ζ = groupRingEvalAtRoots p c' ζ) →
    ‖∑ a, c a - ∑ a, c' a‖ ≤ B * ((p : ℝ)⁻¹) ^ (h * k)

def lin {K : Type} [Field K] {R : ℕ} (M0 M1 : Matrix (Fin R) (Fin R) K) : Matrix (Fin R) (Fin R) (PowerSeries K) :=
  Matrix.of fun i j => PowerSeries.C (M0 i j) + PowerSeries.X * PowerSeries.C (M1 i j)
def cf {K : Type} [Field K] {R : ℕ} (n : ℕ) (M : Matrix (Fin R) (Fin R) (PowerSeries K)) : Matrix (Fin R) (Fin R) K :=
  Matrix.of fun i j => PowerSeries.coeff n (M i j)
def MinimalOrMinorStatement : Prop := ∀ (K : Type) [Field K] (R g : ℕ) (M : Matrix (Fin R) (Fin R) (PowerSeries K)),
    (cf 0 M).rank ≤ g →
    (∀ (I J : Finset (Fin R)) (m : ℕ), m < 3 → PowerSeries.coeff m (sortedMinor (g + 3) M I J) = 0) ∧
    (∀ I J : Finset (Fin R), PowerSeries.coeff 3 (sortedMinor (g + 3) M I J) =
      PowerSeries.coeff 3 (sortedMinor (g + 3) (lin (cf 0 M) (cf 1 M)) I J)) ∧
    ∀ r : Fin R → PowerSeries K, (∀ (i : Fin R) (m : ℕ), m < 2 → PowerSeries.coeff m ((M *ᵥ r) i) = 0) →
      ∀ I J' : Finset (Fin R), I.card = g + 3 → J'.card = g + 2 →
        ∑ j ∈ J'ᶜ, insertionSign J' j * PowerSeries.coeff 0 (r j) *
          PowerSeries.coeff 3 (sortedMinor (g + 3) M I (insert j J')) = 0
def LeadingFormAtProjector : Prop := (∀ (K : Type) [Field K] (R g : ℕ) (P M1 : Matrix (Fin R) (Fin R) K), P * P = P →
      (1 - P).rank = g → (∀ I J : Finset (Fin R), I.card = g + 3 → J.card = g + 3 →
        PowerSeries.coeff 3 (sortedMinor (g + 3) (lin (1 - P) M1) I J) = 0) → (P * M1 * P).rank ≤ 2) ∧
    ∀ (R m n : ℕ) (M0 : Matrix (Fin R) (Fin R) ℂ_[p]) (I J : Finset (Fin R)),
      Continuous fun M1 : Fin R → Fin R → ℂ_[p] => PowerSeries.coeff n (sortedMinor m (lin M0 (Matrix.of M1)) I J)
def AlternatingRankLeTwo : Prop := ∀ (K U Y : Type) [Field K] [Infinite K] [AddCommGroup U] [Module K U] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K U] (μ : U →ₗ[K] U →ₗ[K] Y), (∀ x, μ x x = 0) →
    (∀ x, Module.finrank K (LinearMap.range (μ x)) ≤ 2) →
    Module.finrank K (Submodule.span K {y | ∃ x x', y = μ x x'}) ≤ 3
def FiniteExponentCharacterDecomposition : Prop := ∀ (G W : Type) [Group G] [AddCommGroup W] [Module ℂ_[p] W] [FiniteDimensional ℂ_[p] W]
    (r : G →* Module.End ℂ_[p] W) (M : Subgroup G) (k : ℕ) (K : Submodule ℂ_[p] W),
    (∀ m ∈ M, r m = 1) → (∀ u v : G, u * v * u⁻¹ * v⁻¹ ∈ M) → (∀ u : G, u ^ p ^ k ∈ M) →
    (∀ u : G, ∀ w ∈ K, r u w ∈ K) → Module.finrank ℂ_[p] W ≤ Module.finrank ℂ_[p] K + 3 →
    ∃ V0 : Subgroup G, M ≤ V0 ∧ V0.index ≠ 0 ∧ V0.index ≤ p ^ (3 * k) ∧ ∀ u ∈ V0, ∀ w : W, r u w - w ∈ K

def MatrixFamilyRankLeTwo : Prop := ∀ (g h : ℕ) (A : ℕ → Matrix (Fin h) (Fin h) (MvPowerSeries (Fin h) ℂ_[p]))
    (rh : Fin h → MvPowerSeries (Fin h) ℂ_[p]) (P : Matrix (Fin h) (Fin h) ℂ_[p])
    (D : (Fin h → ℂ_[p]) → Matrix (Fin h) (Fin h) ℂ_[p]) (s : Fin h → ℂ_[p])
    (q : (k : ℕ) → Fin h → Fin h → ZMod (p ^ k)) (π : Equiv.Perm (Fin h)) (C : ℝ), 4 ≤ h → 0 ≤ C → (∀ i, s i ≠ 0) →
    (∀ k i j, HasTateGaussNormLe p k (A k i j) (C * (p : ℝ) ^ k)) → (∀ k i, HasTateGaussNormLe p k (rh i) C) →
    (∀ k z, isLevelTorsionPoint p k z → ∀ i, evalCpPowerSeries p z (rh i) = contractionCoeffAtRoots p s (q k) π i fun m => 1 + z m) →
    (∀ k z, isLevelTorsionPoint p k z → seriesMatrixEval p z (A k) = seriesMatrixEval p z (A (k + 1))) →
    P * P = P → (1 - P).rank = g → (∀ k, seriesMatrixEval p 0 (A k) = 1 - P) →
    (∀ k y, seriesMatrixEval p 0 (directionalDerivationMatrix p y (A k)) = -D y) →
    (∀ k z, isLevelTorsionPoint p k z → z ≠ 0 → (seriesMatrixEval p z (A k) ^ 2).rank ≤ g ∧ ∀ u : Fin h → ℂ_[p], ∃ β : ℂ_[p],
      (seriesMatrixEval p z (A k) * (1 - seriesMatrixEval p z (A k)) ^ 2) *ᵥ u = β • seriesVectorEval p z rh) →
    (∀ k z, isLevelTorsionPoint p k z → seriesMatrixEval p z (A k) *ᵥ seriesVectorEval p z rh = 0 ∧ ∀ y : Fin h → ℂ_[p], y ᵥ* P = 0 →
      seriesMatrixEval p z (A k) *ᵥ seriesVectorEval p z (directionalDerivationVector p y rh) +
        seriesMatrixEval p z (directionalDerivationMatrix p y (A k)) *ᵥ seriesVectorEval p z rh = 0) →
    ∃ φ : Fin h → ℂ_[p], ∀ y : Fin h → ℂ_[p], y ᵥ* P = 0 →
      (P * (D y + vecMulVec (seriesVectorEval p 0 (directionalDerivationVector p y rh)) φ -
        (φ ⬝ᵥ seriesVectorEval p 0 (directionalDerivationVector p y rh)) • (1 : Matrix (Fin h) (Fin h) ℂ_[p])) * P).rank ≤ 2
end
end AbsoluteGrothendieck.InnerNilpotentPart
