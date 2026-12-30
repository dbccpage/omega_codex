import Gln.AutomorphicForms.GeneralLinear.Background.NearlyEquivalentForms
import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.ClosedFamilyPoleOrders

open NumberField IsDedekindDomain RamanujanSelberg Polynomial Filter Topology Set
open scoped Classical NNReal ENNReal ComplexConjugate

noncomputable section
namespace GeneralLinearForms.PrimePowerMeans
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.LargePlaceSets

section
variable {F : Type} [Field F] [NumberField F]
def M1 (S : Finset (Pl F)) (g : PlaceExponentPair F → ℝ≥0) : ℝ≥0∞ := mean Qp fun p => ‖lw S (fun _ => 1) p‖₊ * g p
end

def PrimePowerMeanLinearCombination : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)),
  (∀ (a : ℝ≥0) (g g' : PlaceExponentPair F → ℝ≥0), M1 S (fun p => a * g p + g' p) = a * M1 S g + M1 S g') ∧
  (∀ g g' : PlaceExponentPair F → ℝ≥0, (∀ p, p.1 ∉ S → g p ≤ g' p) → M1 S g ≤ M1 S g') ∧
  ∀ (g : PlaceExponentPair F → ℝ≥0) (r : ℂ), HasSimplePoleOnLogDerivSeries (Ici 1) S (fun p => ((g p : ℝ) : ℂ)) r → ∃ r' : ℝ≥0, ((r' : ℝ) : ℂ) = r ∧ M1 S g = r'
def ConvergentSeriesMeanZero : Prop := ∀ (ι : Type) (Q : ι → ℝ) (f : ι → ℝ≥0), (∀ p, 1 < Q p) → Summable (fun p => (f p : ℝ) / Q p) → mean Q f = 0
def PrimePowerMeanOfSummable : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)) (g : PlaceExponentPair F → ℝ≥0),
  Summable (fun p : PlaceExponentPair F => if p.1 ∈ S then 0 else (g p : ℝ) * Real.log (q p.1) / Qp p) → M1 S g = 0
def PrimePowerMeanFinitePlacesInvariance : Prop := ∀ (F : Type) [Field F] [NumberField F] (S T : Finset (Pl F)) (g : PlaceExponentPair F → ℝ≥0) (A t : ℝ), S ⊆ T → t < 1 →
  (∀ p, p.1 ∉ S → (g p : ℝ) ≤ A * Qp p ^ t) → M1 S g = M1 T g
def HigherPrimePowersMeanZero : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)) (g : PlaceExponentPair F → ℝ≥0) (A : ℝ), (∀ p, p.1 ∉ S → (g p : ℝ) ≤ A) → (∀ v ∉ S, g (v, 1) = 0) → M1 S g = 0
def PlaceNormIsPrimePower : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F), ∃ p f : ℕ, p.Prime ∧ 1 ≤ f ∧ f ≤ Module.finrank ℚ F ∧ Ideal.absNorm v.asIdeal = p ^ f ∧ (p : 𝓞 F) ∈ v.asIdeal

end GeneralLinearForms.PrimePowerMeans
