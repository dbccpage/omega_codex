import Gln.AutomorphicForms.GeneralLinear.InducedSystems.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise Topology

noncomputable section
namespace GeneralLinearForms.TowerSystems
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.IsobaricUniqueness

structure EulerPolynomialRules : Prop where
  inj : ∀ a b : Multiset ℂ, (∀ z ∈ a, z ≠ 0) → (∀ z ∈ b, z ≠ 0) → (∀ X, eulerFactorPolynomial a X = eulerFactorPolynomial b X) → a = b
  root : ∀ (a : Multiset ℂ) (f : ℕ) (X : ℂ), 0 < f → eulerFactorPolynomial (a.bind (Polynomial.nthRoots f)) X = eulerFactorPolynomial a (X ^ f)
  cyc : ∀ (a : Multiset ℂ) (ζ X : ℂ) (g : ℕ), 0 < orderOf ζ →
    eulerFactorPolynomial (∑ i ∈ Finset.range (g * orderOf ζ), a.map (· * ζ ^ i)) X = eulerFactorPolynomial (a.map (· ^ orderOf ζ)) (X ^ orderOf ζ) ^ g
  tower : ∀ (z : ℂ) (f g : ℕ), 0 < f → 0 < g → (Polynomial.nthRoots f z).bind (Polynomial.nthRoots g) = Polynomial.nthRoots (g * f) z
def TowerEulerPolynomialRules : Prop := EulerPolynomialRules

def St_fib : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (v : Pl k), ∃ T : Finset (Pl K), (∀ w, w ∈ T ↔ w.under (𝓞 k) = v) ∧
  ∑ w ∈ T, ed k w * fd k w = Module.finrank k K ∧ (∀ w ∈ T, 0 < ed k w) ∧
  ∀ c : Sys K, ind k c v = ∑ w ∈ T, (c w).bind (Polynomial.nthRoots (fd k w))
def TowerTransitivity₂ : Prop := ∀ (k M K : Type) [Field k] [NumberField k] [Field M] [NumberField M] [Field K] [NumberField K] [Algebra k M] [Algebra M K] [Algebra k K]
  [IsScalarTower k M K], (∀ w : Pl K, (w.under (𝓞 M)).under (𝓞 k) = w.under (𝓞 k) ∧
    fd k w = fd k (w.under (𝓞 M)) * fd M w ∧ ed k w = ed k (w.under (𝓞 M)) * ed M w) ∧
  (∀ a : Sys k, res K (res M a) = res K a) ∧ ∀ c : Sys K, ind k (ind M c) = ind k c

end GeneralLinearForms.TowerSystems
