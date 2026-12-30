import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.ReductionTheory
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.AdelicAnalysis

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}
def columnStepMeasure (l : ℕ) (ν : Measure (G k n)) : Measure (G k n) := ((muP k (Fin l)).prod ν).map fun p => p.2 * col l p.1
def columnStepDomain (l : ℕ) (B : Set (G k n)) : Set (G k n) := {g | ∃ x ∈ Set.univ.pi (fun _ : Fin l => D0 k), ∃ y ∈ B, g = y * col l x}
structure UnipotentHaarMeasureProperties (l : ℕ) (ν : Measure (G k n)) (B : Set (G k n)) : Prop where
  sf : SigmaFinite ν
  ae : ∀ᵐ y ∂ν, IsUnipotentTrivialColumns₂ l y
  left : ∀ z, IsUnipotentTrivialColumns₂ l z → ν.map (z * ·) = ν
  right : ∀ z, IsUnipotentTrivialColumns₂ l z → ν.map (· * z) = ν
  inv : ν.map (·⁻¹) = ν
  cjU : ∀ (h : l ≤ n) (a : G k l), ν.map (fun y => (up h a)⁻¹ * y * up h a) = ENNReal.ofReal (Real.exp (((n : ℝ) - l) * lnd a)) • ν
  cjT : ∀ t : Fin n → (Ad k)ˣ, ν.map (fun y => (dg t)⁻¹ * y * dg t) =
    ENNReal.ofReal (Real.exp (∑ a : Fin n, ∑ b : Fin n, if a < b ∧ l ≤ b.val then ln (t a) - ln (t b) else 0)) • ν
  mB : MeasurableSet B
  one : ν B = 1
  om : ∃ C, B ⊆ BoundedEntriesSet₂ C
  zB : ∀ y ∈ B, IsUnipotentTrivialColumns₂ l y
  uq : ∀ y : G k n, IsUnipotentTrivialColumns₂ l y → ∃! γ : {γ : GL (Fin n) k // IsUnipotentTrivialColumns₂ l γ}, rat γ.1 * y ∈ B
end

def St_cont : Prop := ∀ (k : Type) [Field k] [NumberField k] (n l : ℕ), Continuous (col l : (Fin l → Ad k) → G k n) ∧
  (∀ h : l ≤ n, Continuous (up h : G k l → G k n)) ∧ Continuous (dg : (Fin n → (Ad k)ˣ) → G k n) ∧
  ∀ a b, Continuous fun g : G k n => g.val a b
def DiracMeasureTrivialSubgroup : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n l : ℕ), n ≤ l → UnipotentHaarMeasureProperties l (Measure.dirac (1 : G k n)) {1}
def ColumnStepIteratedIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n l : ℕ) (ν : Measure (G k n)) (B : Set (G k n)), l < n → UnipotentHaarMeasureProperties (l + 1) ν B →
  (∀ f : G k n → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂columnStepMeasure l ν = ∫⁻ x, ∫⁻ y, f (y * col l x) ∂ν ∂muP k (Fin l)) ∧
  (∀ᵐ y ∂columnStepMeasure l ν, IsUnipotentTrivialColumns₂ l y) ∧ MeasurableSet (columnStepDomain l B) ∧ columnStepMeasure l ν (columnStepDomain l B) = 1 ∧ (∀ y ∈ columnStepDomain l B, IsUnipotentTrivialColumns₂ l y) ∧
  (∃ C, columnStepDomain l B ⊆ BoundedEntriesSet₂ C) ∧ ∀ f : G k n → ℝ≥0∞, Measurable f → IsInvariantUnipotentTrivialColumns (l + 1) f →
    ∫⁻ y in columnStepDomain l B, f y ∂columnStepMeasure l ν = ∫⁻ x in Set.univ.pi fun _ => D0 k, f (col l x) ∂muP k (Fin l)
def ColumnStepConjugationModuli : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n l : ℕ) (ν : Measure (G k n)) (B : Set (G k n)), l < n → UnipotentHaarMeasureProperties (l + 1) ν B →
  (∀ (h : l ≤ n) (a : G k l), (columnStepMeasure l ν).map (fun y => (up h a)⁻¹ * y * up h a) =
    ENNReal.ofReal (Real.exp (((n : ℝ) - l) * lnd a)) • columnStepMeasure l ν) ∧
  ∀ t : Fin n → (Ad k)ˣ, (columnStepMeasure l ν).map (fun y => (dg t)⁻¹ * y * dg t) =
    ENNReal.ofReal (Real.exp (∑ a : Fin n, ∑ b : Fin n, if a < b ∧ l ≤ b.val then ln (t a) - ln (t b) else 0)) • columnStepMeasure l ν
def ColumnStepTranslationInvariance : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n l : ℕ) (ν : Measure (G k n)) (B : Set (G k n)), l < n → UnipotentHaarMeasureProperties (l + 1) ν B →
  (∀ z, IsUnipotentTrivialColumns₂ l z → (columnStepMeasure l ν).map (z * ·) = columnStepMeasure l ν ∧ (columnStepMeasure l ν).map (· * z) = columnStepMeasure l ν) ∧ (columnStepMeasure l ν).map (·⁻¹) = columnStepMeasure l ν
def ColumnStepFundamentalDomain : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n l : ℕ) (ν : Measure (G k n)) (B : Set (G k n)), l < n → UnipotentHaarMeasureProperties (l + 1) ν B →
  ∀ y : G k n, IsUnipotentTrivialColumns₂ l y → ∃! γ : {γ : GL (Fin n) k // IsUnipotentTrivialColumns₂ l γ}, rat γ.1 * y ∈ columnStepDomain l B
def ColumnMeasureInductionStep : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n l : ℕ) (ν : Measure (G k n)) (B : Set (G k n)), l < n → UnipotentHaarMeasureProperties (l + 1) ν B →
  UnipotentHaarMeasureProperties l (columnStepMeasure l ν) (columnStepDomain l B)

end GeneralLinearForms.ReductionTheory
