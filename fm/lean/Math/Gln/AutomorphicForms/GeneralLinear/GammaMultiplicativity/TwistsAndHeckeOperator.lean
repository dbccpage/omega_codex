import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.TwoSidesDefs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def ExistsInfinitelyManyUnitaryTwists : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] (v : Pl k) (S : Finset (Pl k)) (m : ℕ), v ∈ S →
  ∃ Z : Set ℂ, Z.Infinite ∧ ∀ ζ ∈ Z, ‖ζ‖ = 1 ∧ ∃ χ T e, IsTwistingIdeleClassCharacter v S T m χ e ζ
def GodementJacquetEquationUnderTwists : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) (S : Finset (Pl k)) (β : Sys k) o, v ∈ S → Par f S β → HasRationalZetaIntegral v f o →
  ∃ (P Q : ℂ[X]) (A B : ℂ → ℂ), P ≠ 0 ∧ Q ≠ 0 ∧ (∀ z ≠ 0, o z = (Q.rootMultiplicity z⁻¹ : ℤ) - P.rootMultiplicity z⁻¹) ∧ ∀ T m χ e ζ, IsTwistingIdeleClassCharacter v S T m χ e ζ → f.n ≤ m →
    ∃ (Z : ℂ → ℂ) (c b : ℂ) (σ : ℝ), Differentiable ℂ Z ∧ Z ≠ 0 ∧ c ≠ 0 ∧ ∀ s : ℂ, σ < s.re → ∃ L L' : ℂ,
      HasProd (fun u : {u // u ∉ S ∪ T} => (eulerFactorPolynomial (β u) (e u * qs u.1 s))⁻¹) L ∧ HasProd (fun u : {u // u ∉ S ∪ T} => (eulerFactorPolynomial ((β u).map (·⁻¹)) ((e u)⁻¹ * qs u.1 s))⁻¹) L' ∧
      Q.eval (ζ * qs v s) * Z s = P.eval (ζ * qs v s) * A s * L ∧ Z (1 - s) = c * exp (b * s) * B s * L'
def ExistsHeckeSumOfTranslates : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (u₁ : Pl k) (a : Multiset ℂ), c ≠ 0 → a.card = m + 1 → (0 : ℂ) ∉ a → ∃ μ₁ : GL (Fin m) (u₁.adicCompletion k) →₀ ℂ,
  (∀ Φ : G k (m + 1) → ℂ, Continuous Φ → IsInvariantRationalUnipotentFromRow (m + 1) Φ → Sat u₁ Φ a → ColumnMeansVanishOn c {g | IsUnipotentFromRow m (gv u₁ g)} (act (μ₁.mapDomain fun y => up m.le_succ (finitePlaceEmbedding u₁ y)) Φ) ∧
    ColumnMeansVanishOn c {g | IsUnipotentFromRow m (gv u₁ g)} (act (μ₁.mapDomain fun y => up m.le_succ (finitePlaceEmbedding u₁ y)) Φ ∘ transposeInverse₃)) ∧
  ∀ (Ξ : G k m → ℂ) (b : Multiset ℂ) χ e, Sat u₁ Ξ b → (0 : ℂ) ∉ b → IsUnramifiedWithValueAt χ u₁ e → e ≠ 0 → ∃ op : ℂ → ℂ, Differentiable ℂ op ∧ op ≠ 0 ∧
    ∀ s h, (μ₁.sum fun y x => x * (tw Ξ χ (h * (finitePlaceEmbedding u₁ y)⁻¹) * exp ((s - 1 / 2) * lnd (h * (finitePlaceEmbedding u₁ y)⁻¹)))) = op s * (tw Ξ χ h * exp ((s - 1 / 2) * lnd h))

end GeneralLinearForms.GammaMultiplicativity
