import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.BigCellSection

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EisensteinSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def BigCellSectionBound : Prop := ∀ (k : Type) [Field k] [NumberField k] (i l : ℕ) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (r : ℕ), SecD S M b Φ Φ' → HasModerateGrowthOfOrder r Φ → HasModerateGrowthOfOrder r Φ' →
  (∃ C₀, ∀ x : Blk (i + l) l → Ad k, rho S M b x ≠ 0 → ∀ p, (∀ v ∉ S, pv v (x p) = 0) → x p ∈ box C₀) ∧
  ∃ (C : ℝ) (B : ℕ), ∀ (z : ℂ) (D : BigCellDecomposition₂ k i l), D.IsAdaptedToPlaces S → ‖D.vl S M b Φ Φ' z‖ ≤ C * hh D.el ^ B * Real.exp (-z.re * lnd D.d)
def CramerHeightBound : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] (i l : ℕ) (S : Finset (Pl k)) (C₀ : ℝ), ∃ (C : ℝ) (B : ℕ), ∀ (ξ : Blk (i + l) l → k) (σ : Equiv.Perm (Fin (i + l))) (g : G k (i + l)) (D : BigCellDecomposition₂ k i l),
  D.IsAdaptedToPlaces S → (∀ p, D.x p ∈ box C₀) → D.el = rat (wb i l * uni ξ * pm σ) * g → hh (rat (uni ξ) : G k (i + l)) ≤ C * Real.exp (lnd D.d) * hh g ^ B
def RationalHeightSumConverges : Prop := ∀ (k : Type) [Field k] [NumberField k] (n i : ℕ), ∃ s : ℕ, Summable fun ξ : Blk n i → k => (hh (rat (uni ξ) : G k n) ^ s)⁻¹
def EisensteinSumMajorant : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] (i l : ℕ) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (r : ℕ), SecD S M b Φ Φ' → HasModerateGrowthOfOrder r Φ → HasModerateGrowthOfOrder r Φ' → IsInvariantRationalUnipotentFromRow i Φ → IsInvariantRationalUnipotentFromRow l Φ' →
  ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∃ (U : RationalParabolicCosets k i l → ℝ) (r' : ℕ), Summable U ∧ ∀ γ g (z : ℂ), z.re = R → ‖sec S M b Φ Φ' z (rat γ.out * g)‖ ≤ U γ * hh g ^ r'
def EisensteinSumAutomorphic : Prop := ∀ (k : Type) [Field k] [NumberField k] (i l : ℕ) (f : G k (i + l) → ℂ) (U : RationalParabolicCosets k i l → ℝ) (r' : ℕ), Continuous f → (∀ γ ∈ RationalParabolicSubgroup k i l, ∀ g, f (rat γ * g) = f g) → Summable U →
  (∀ γ g, ‖f (rat γ.out * g)‖ ≤ U γ * hh g ^ r') → Continuous (eis f) ∧ (∀ g, ‖eis f g‖ ≤ (∑' γ, U γ) * hh g ^ r') ∧ IsInvariantRationalUnipotentFromRow (i + l) (eis f) ∧ (∀ v a, Sat v f a → Sat v (eis f) a) ∧
    (∀ M, Lev Set.univ M f → Lev Set.univ M (eis f)) ∧ ∀ (t : (Ad k)ˣ) (w : ℂ), (∀ g, f (blockScalarDiagonal (i + l) t * g) = w * f g) → ∀ g, eis f (blockScalarDiagonal (i + l) t * g) = w * eis f g
def BigCellSectionSatake : Prop := ∀ (k : Type) [Field k] [NumberField k] (i l : ℕ) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ) (u : Pl k) (α β : Multiset ℂ), SecD S M b Φ Φ' → u ∉ S → Sat u Φ α → Sat u Φ' β →
  Sat u (sec S M b Φ Φ' z) (α + β.map (· * (q u : ℂ) ^ z))

end GeneralLinearForms.EisensteinSums
