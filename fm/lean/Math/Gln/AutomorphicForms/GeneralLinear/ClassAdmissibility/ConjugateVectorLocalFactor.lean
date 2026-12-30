import Gln.AutomorphicForms.GeneralLinear.ClassAdmissibility.ConvolutionEigenspaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ClassAdmissibility
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

open GeneralLinearForms.ForcedZeros GeneralLinearForms.MirabolicExpansion
def ConjugateVectorParameters : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (η : (Ad k)ˣ →* ℂ) (S : Set (Pl k)) (A : Sys k) (w : AdelicBoundedContinuous k n), IsChar η → In η S A w → ∃ (η' : (Ad k)ˣ →* ℂ) (w' : AdelicBoundedContinuous k n), IsChar η' ∧
  (∀ g, w' g = conj (w g)) ∧ In η' S (cj A) w' ∧ ∀ p g, co (-c) p w' g = conj (co c p w g)
def UnramifiedRankinSelbergLocalFactor : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (v : Pl k) (S : Finset (Pl k)) (D : (Ad k)ˣ) (t' : Fin n → (Ad k)ˣ) (η η' : (Ad k)ˣ →* ℂ) (A B : Sys k), 0 < n → v ∉ S → IsDif D → ‖pv v D.val‖ = 1 →
  Base 1 D S t' → Base 1 D (insert v S : Finset (Pl k)) t' → (A v).prod ≠ 0 → (B v).prod ≠ 0 → (∃ w₀ : AdelicBoundedContinuous k n, In η S A w₀ ∧ co 1 0 w₀ (dg t') ≠ 0) → (∃ w₀ : AdelicBoundedContinuous k n, In η' S B w₀ ∧ co (-1) 0 w₀ (dg t') ≠ 0) →
  ∃ C₀ : GL (Fin n) (v.adicCompletion k) → ℂ, LocalMeanTorusSeriesCondition v 0 C₀ (eulerFactorPolynomial (ten (A v) (B v))) ∧ ∀ w w' : AdelicBoundedContinuous k n, In η S A w → In η' S B w' → ∀ (z y : G k n) x, gv v z = 1 → gv v y = 1 →
    (if ∀ i, ‖lastRow₄ x i - lastRow₄ 1 i‖ ≤ 1 then co 1 0 w (z * finitePlaceEmbedding v x) * co (-1) 0 w' (y * finitePlaceEmbedding v x) else 0) = C₀ x * (co 1 0 w z * co (-1) 0 w' y)

end GeneralLinearForms.ClassAdmissibility
