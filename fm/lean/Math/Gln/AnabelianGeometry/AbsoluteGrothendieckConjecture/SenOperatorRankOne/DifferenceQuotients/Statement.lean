import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.HodgeTateGammaModules

namespace AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

abbrev cpSeriesVector (p : ℕ) [Fact p.Prime] (R : ℕ) : Type := Fin R → MvPowerSeries (Fin 1) ℂ_[p]

theorem hasSubst_complexPadic_binomial_sub_one (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) :
    HasSubst (fun _ : Fin 1 => (padicBinomialSeries₂ (rankOneBaseCp p).ι a - 1 : MvPowerSeries (Fin 1) ℂ_[p])) :=
  hasSubst_of_constantCoeff_zero fun _ => by
    rw [map_sub, map_one, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.constantCoeff_padicBinomialSeries, sub_self]

def cocycleOperator (p : ℕ) [Fact p.Prime] {R : ℕ} (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (a : ℤ_[p]) : Module.End ℂ_[p] (cpSeriesVector p R) where
  toFun v := cocycleVectorAction p U a v
  map_add' v w := by
    have e : (fun i => binomialSubstBase p a ((v + w) i)) =
        (fun i => binomialSubstBase p a (v i)) + (fun i => binomialSubstBase p a (w i)) := by
      funext i
      exact subst_add (hasSubst_complexPadic_binomial_sub_one p a) (v i) (w i)
    show (cocycleBaseChangeCp p U a).mulVec _ = (cocycleBaseChangeCp p U a).mulVec _ + (cocycleBaseChangeCp p U a).mulVec _
    rw [e, Matrix.mulVec_add]
  map_smul' c v := by
    have e : (fun i => binomialSubstBase p a ((c • v) i)) = c • (fun i => binomialSubstBase p a (v i)) := by
      funext i
      exact subst_smul (hasSubst_complexPadic_binomial_sub_one p a) c (v i)
    show (cocycleBaseChangeCp p U a).mulVec _ = c • (cocycleBaseChangeCp p U a).mulVec _
    rw [e, Matrix.mulVec_smul]

def hasOperatorNormLe (p : ℕ) [Fact p.Prime] {R : ℕ} (r ε : ℝ) (φ : Module.End ℂ_[p] (cpSeriesVector p R)) :
    Prop :=
  ∀ v : cpSeriesVector p R, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) →
    (∀ i, φ v i ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) ∧ vectorGaussNorm r (φ v) ≤ ε * vectorGaussNorm r v

def cocycleDiffQuotOperator (p : ℕ) [Fact p.Prime] {R : ℕ} (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (b : ℤ_[p]) : Module.End ℂ_[p] (cpSeriesVector p R) :=
  ((rankOneBaseCp p).ι (b - 1))⁻¹ • (cocycleOperator p U b - 1)

def maxIdealPowGaussNormLe : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ) (f : padicIntSeries p), f ∈ padicSeriesMaxIdeal p ^ k → ∀ r : ℝ,
    (p : ℝ)⁻¹ ≤ r → r < 1 →
    MvPowerSeries.map (rankOneBaseCp p).ι f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r ∧
      polyradiusGaussNorm (fun _ : Fin 1 => r) (MvPowerSeries.map (rankOneBaseCp p).ι f) ≤ r ^ k

def cocycleOperatorNormLeOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : ℕ) (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (a : ℤ_[p])
    (r : ℝ), 0 ≤ r → r < 1 → hasOperatorNormLe p r 1 (cocycleOperator p U a)

def cocycleOperatorMul : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R m0 : ℕ) (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)),
    isGammaModuleCocycle p R m0 U → ∀ a b, isOneModPow p m0 a → isOneModPow p m0 b →
      cocycleOperator p U (a * b) = cocycleOperator p U a * cocycleOperator p U b

def cocycleOperatorTendstoOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R m0 : ℕ) (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)),
    isGammaModuleCocycle p R m0 U → ∀ r : ℝ, (p : ℝ)⁻¹ ≤ r → r < 1 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ c in 𝓝 (1 : ℤ_[p]), isOneModPow p m0 c → hasOperatorNormLe p r ε (cocycleOperator p U c - 1)

def contractingElementExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (R m0 : ℕ) (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)),
    isGammaModuleCocycle p R m0 U →
    ∃ a0 : ℤ_[p], a0 ≠ 1 ∧ isOneModPow p m0 a0 ∧ isOneModPow p 2 a0 ∧
      (∀ i j, U a0 i j - (1 : Matrix (Fin R) (Fin R) (padicIntSeries p)) i j ∈ padicSeriesMaxIdeal p ^ 2) ∧
      ∀ n : ℕ, hasOperatorNormLe p (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n) ((p : ℝ) ^ 2)⁻¹
        (cocycleOperator p U (a0 ^ p ^ (n + 3)) - 1)

def normPowSubOneEq : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ a : ℤ_[p], ‖a - 1‖ ≤ (p : ℝ)⁻¹ → ∀ x : ℕ,
    ‖a ^ x - 1‖ = ‖(x : ℤ_[p])‖ * ‖a - 1‖

def natPowersApproximate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ a b : ℤ_[p], ‖a - 1‖ ≤ (p : ℝ)⁻¹ → ‖b - 1‖ ≤ ‖a - 1‖ →
    ∀ L : ℕ, ∃ x : ℕ, ‖b - a ^ x‖ ≤ ‖a - 1‖ * ((p : ℝ) ^ L)⁻¹

def diffQuotPowNormLe : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (R m0 : ℕ) (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)),
    isGammaModuleCocycle p R m0 U → ∀ a : ℤ_[p], isOneModPow p m0 a → a ≠ 1 → ‖a - 1‖ ≤ (p : ℝ)⁻¹ →
    ∀ M r : ℝ, 1 ≤ M → ‖a - 1‖ * M ≤ (p : ℝ)⁻¹ → 0 ≤ r → r < 1 →
      hasOperatorNormLe p r M (cocycleDiffQuotOperator p U a) → ∀ x : ℕ, 1 ≤ x →
        hasOperatorNormLe p r (2 * ‖a - 1‖ * M ^ 2) (cocycleDiffQuotOperator p U (a ^ x) - cocycleDiffQuotOperator p U a)

def diffQuotCauchy : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (R m0 : ℕ) (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)),
    isGammaModuleCocycle p R m0 U → ∃ c : ℝ, ∀ n : ℕ, ∃ δ0 : ℝ, 0 < δ0 ∧
      (∀ b : ℤ_[p], b ≠ 1 → ‖b - 1‖ ≤ δ0 →
        hasOperatorNormLe p (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n) ((p : ℝ) ^ ((n : ℝ) + c)) (cocycleDiffQuotOperator p U b)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ b b' : ℤ_[p], b ≠ 1 → b' ≠ 1 → ‖b - 1‖ ≤ δ →
        ‖b' - 1‖ ≤ δ →
        hasOperatorNormLe p (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n) ε (cocycleDiffQuotOperator p U b - cocycleDiffQuotOperator p U b')

end

end AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients
