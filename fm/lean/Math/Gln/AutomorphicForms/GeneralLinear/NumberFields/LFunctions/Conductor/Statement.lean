import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.Statement
import Gln.GaussianModel.QuaternionForms.Ramification.LocalFields.UpperNumbering

open NumberField Complex RamanujanSelberg MeasureTheory
open QuaternionForms (WeilGroup)
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.SelbergMembership (ig)

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
structure HasFunctionalEquation {ι : Type} (Q : ι → ℝ) (β : ι → Multiset ℂ) (μ : Multiset ℂ) (N : ℝ) (ε : ℂ) : Prop where
  roots : ∃ D, ∀ v, (β v).card ≤ D ∧ ∀ z ∈ β v, z ≠ 0 ∧ ‖z‖ ≤ 1
  shifts : ∀ m ∈ μ, 0 ≤ m.re
  pos : 0 < N
  norm : ‖ε‖ = 1
  out : ∃ (T : Multiset ℝ) (Λ : ℂ → ℂ), Differentiable ℂ Λ ∧ (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧ ∀ s : ℂ, 2 < s.re →
    HasProd (fun v => (eulerFactorPolynomial (β v) ((Q v : ℂ) ^ (-s)))⁻¹) (Λ s * ig μ s / ((N : ℂ) ^ (s / 2) * (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod))
def inert (t : K →+* PadicAlgCl p) : Subgroup (WeilGroup p) := WeilGroup.inertia p ⊓ ⨅ x, MulAction.stabilizer (WeilGroup p) (t x)
def codim (J : Subgroup (WeilGroup p)) (F : LG p → ℂ) (s : ℝ) : ℝ := (F 1 - ∫ τ, F (τ, 1) ∂QuaternionForms.Ram.prob (QuaternionForms.Local.up (WeilGroup.ramificationGroup p) J s)).re
def swanIntegral (J : Subgroup (WeilGroup p)) (F : LG p → ℂ) : ℝ := ∫ s in Set.Ioi 1, codim J F s
def artin (J : Subgroup (WeilGroup p)) (F : LG p → ℂ) (β : Multiset ℂ) : ℝ := (F 1).re - β.card + swanIntegral J F

variable (K) in
def Conductor (R : Family) : Prop := ∀ (γ : Sys K) Y, Has Y γ → ∃ a : Pl K →₀ ℝ, 0 ≤ a ∧
  (∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) v, PlaceOf t v → IntegrableOn (codim (inert t) (R t γ)) (Set.Ioi 1) ∧ a v = artin (inert t) (R t γ) (lr γ v)) ∧
  ∃ μ ε, (∀ μ' N ε', HasFunctionalEquation q (lr γ) μ' N ε' ↔ μ' = μ ∧ N = |(discr K : ℝ)| ^ Y.rank * (a.prod fun v x => q v ^ x) ∧ ε' = ε) ∧ ∀ l T, Link.Whole γ l T → Link.Artin.Match l μ

def JoinCond : Prop := FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
  FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) → AllWeakTransfers →
  ∀ R : Family, IsRec R → ∀ (K : Type) [Field K] [NumberField K], Conductor K R

end GeneralLinearForms.EpsilonFactors₂
