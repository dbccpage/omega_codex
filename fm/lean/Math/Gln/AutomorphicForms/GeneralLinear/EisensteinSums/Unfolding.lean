import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.UnipotentCoefficientColumns

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.EisensteinSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def BigCellUnfolding : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l : ℕ) (c : k) (f : G k (i + l) → ℂ) (V : (Blk (i + l) l → k) → ℝ) (r : ℕ), Continuous f → (∀ (u : Blk (i + l) i → Ad k) h, f (uni u * h) = f h) →
  (∀ γ ∈ RationalParabolicSubgroup k i l, ∀ h, f (rat γ * h) = f h) → Summable V → (∀ ξ h, ‖f (rat (wb i l * uni ξ) * h)‖ ≤ V ξ * hh h ^ r) →
  Continuous (fun h => ∑' ξ : Blk (i + l) l → k, f (rat (wb i l * uni ξ) * h)) ∧ IsInvariantRationalUnipotentFromRow 0 (fun h => ∑' ξ : Blk (i + l) l → k, f (rat (wb i l * uni ξ) * h)) ∧
  ∃ C : ℝ, ∀ h, ∫⁻ X : Blk (i + l) l → Ad k, ‖f (wb i l * uni X * h)‖ₑ ∂muP k _ ≤ ENNReal.ofReal (C * hh h ^ r) ∧
    PiU c (fun h => ∑' ξ : Blk (i + l) l → k, f (rat (wb i l * uni ξ) * h)) h = ∫ X, f (wb i l * uni X * h) * conj (psi (algebraMap k _ c * sup 0 (uni X : G k (i + l)))) ∂muP k (Blk (i + l) l)
def LeviUnipotentConjKeepsMeasure : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l : ℕ) (a : G k i) (d : G k l), Uni a → Uni d → ∃ T : (Blk (i + l) l → Ad k) → (Blk (i + l) l → Ad k), @MeasurePreserving _ _ MeasurableSpace.pi MeasurableSpace.pi T (muP k _) (muP k _) ∧
  ∀ X, (uni X * (nuA a * up (Nat.le_add_left l i) d) : G k (i + l)) = nuA a * up (Nat.le_add_left l i) d * uni (T X) ∧ sup 0 (uni (T X) : G k (i + l)) = sup 0 (uni X : G k (i + l))
def WhittakerCoefficientFubini : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (Ω : Type) [TopologicalSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [SigmaFinite μ] (K : G k m → Ω → ℂ) (B : ℝ≥0∞),
  Continuous (fun p : G k m × Ω => K p.1 p.2) → B < ⊤ → (∀ a, Uni a → ∫⁻ X, ‖K a X‖ₑ ∂μ ≤ B) →
  co c 0 (fun a => ∫ X, K a X ∂μ) 1 = ∫ X, co c 0 (fun a => K a X) 1 ∂μ ∧ Continuous (fun X => co c 0 (fun a => K a X) 1) ∧ ∫⁻ X, ‖co c 0 (fun a => K a X) 1‖ₑ ∂μ ≤ B

end GeneralLinearForms.EisensteinSums
