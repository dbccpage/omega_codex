import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.TwistsAndHeckeOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity

def halfShiftedNormPower {k : Type} [Field k] [NumberField k] (u : Pl k) (e s : ℂ) : ℂ := e * exp (-(s - 1 / 2) * Real.log (q u))

def TwistedSphericalHeckeEigenvalues : Prop := ∀ (k : Type) [Field k] [NumberField k] (u : Pl k) (m : ℕ) ϖ (Ξ : G k m → ℂ) (b : Multiset ℂ) χ (e s : ℂ) (h : G k m), Unif u ϖ → Sat u Ξ b → IsUnramifiedWithValueAt χ u e →
  IsRightSpherical u (fun x => tw Ξ χ (h * finitePlaceEmbedding u x) * exp ((s - 1 / 2) * lnd (h * finitePlaceEmbedding u x))) ∧
  ∀ j ≤ m, NormalisedHeckeOperator₂ u ϖ j (fun x => tw Ξ χ (h * finitePlaceEmbedding u x) * exp ((s - 1 / 2) * lnd (h * finitePlaceEmbedding u x))) = ((b.map (halfShiftedNormPower u e s * ·)).esymm j) • fun x => tw Ξ χ (h * finitePlaceEmbedding u x) * exp ((s - 1 / 2) * lnd (h * finitePlaceEmbedding u x))
def DualInvertsSatakeParameters : Prop := ∀ (m : ℕ) (β : Multiset ℂ) (F : MvPolynomial ℕ ℂ), β.card = m → (0 : ℂ) ∉ β → (∀ j ∈ F.vars, j ≤ m + 1) → MvPolynomial.eval (ev1 m β) (dl m F) = MvPolynomial.eval (ev1 m (β.map (·⁻¹))) F
def ProductAtInverseTwistedParameters : Prop := ∀ (qq : ℝ) (m : ℕ) (b : Multiset ℂ) (e : ℂ) (N : ℕ) (P : Fin N → ℂ[X]) (c₀ : Fin N → ℂ) (i : Fin N → ℕ) (ε : Fin N → ℤ), 1 < qq → b.card = m → (0 : ℂ) ∉ b → e ≠ 0 → (∀ r, P r ≠ 0 ∧ c₀ r ≠ 0 ∧ 0 < i r ∧ i r ≤ m ∧ ε r ≠ 0) →
  Differentiable ℂ (fun s : ℂ => ∏ r, (((b.map fun z => (e * exp (-(s - 1 / 2) * Real.log qq) * z)⁻¹).powersetCard (i r)).map fun I => (P r).eval (c₀ r * I.prod ^ ε r)).prod) ∧
  (fun s : ℂ => ∏ r, (((b.map fun z => (e * exp (-(s - 1 / 2) * Real.log qq) * z)⁻¹).powersetCard (i r)).map fun I => (P r).eval (c₀ r * I.prod ^ ε r)).prod) ≠ 0

end GeneralLinearForms.LocalZetaFunction
