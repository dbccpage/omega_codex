import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Statement.RationalField
import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.UnitaryProductLifts

open NumberField Complex RamanujanSelberg
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

section
variable {k : Type} [Field k] [NumberField k]
def Critical (S : Finset (Pl k)) (a : Pl k → Multiset ℂ) : Prop := ∃ (T : Multiset ℝ) (H : ℂ → ℂ), Meromorphic H ∧ DifferentiableOn ℂ H {s | 0 < s.re} ∧
  (∀ s : ℂ, 0 < s.re → H s = 0 → s.re = 1 / 2) ∧
  ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (a v) (qs v.1 s))⁻¹) (H s / (T.map fun τ : ℝ => s - 1 - τ * I).prod)
def AllCompletions (S : Finset (Pl k)) (a : Pl k → Multiset ℂ) : Prop := ∀ (β : Pl k → Multiset ℂ) (μ : Multiset ℂ) (N : ℝ) (ε : ℂ) (L Λ : ℂ → ℂ), 0 < N →
  IsEuler S (fun v => eulerFactorPolynomial (a v)) L → Differentiable ℂ Λ → (∀ s, Λ s = ε * conj (Λ (1 - conj s))) → (∀ s : ℂ, 2 < s.re → Λ s * loc S β μ s = (N : ℂ) ^ (s / 2) * L s) →
  ∀ s, Λ s = 0 → s.re = 1 / 2
def Completes (d : ℕ) (S : Finset (Pl k)) (T : Multiset ℝ) (L : ℂ → ℂ) : Prop := ∃ (β : Pl k → Multiset ℂ) (μ : Multiset ℂ) (N : ℝ) (ε : ℂ) (Λ : ℂ → ℂ),
  (∀ v ∈ S, (β v).card ≤ d ∧ ∀ z ∈ β v, ‖z‖ ≤ 1) ∧ μ.card = Module.finrank ℚ k * d ∧ (∀ m ∈ μ, 0 ≤ m.re) ∧ 0 < N ∧ ‖ε‖ = 1 ∧ Differentiable ℂ Λ ∧
  (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧ (∀ s, Λ s = 0 → s.re = 1 / 2) ∧
  ∀ s : ℂ, 2 < s.re → Λ s * loc S β μ s = (N : ℂ) ^ (s / 2) * (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod * L s
end

variable (K : Type) [Field K] [NumberField K]
def Grand : Prop := ∀ (s : ℕ) (f : Fin s → Form K) (m : ℕ) (r : Param (UnitaryGroupProduct fun i => (f i).n) m) (S : Finset (Pl K)) (u : Pl K → UnitaryGroupProduct fun i => (f i).n),
  (∀ v ∉ S, SatAt f v (u v)) → Critical S (fun v => (r (u v)).val.charpoly.roots) ∧ AllCompletions S (fun v => (r (u v)).val.charpoly.roots) ∧
    ∃ (S₀ : Finset (Pl ℚ)) (S' : Finset (Pl K)) (T : Multiset ℝ) (L : ℂ → ℂ), S ⊆ S' ∧ (∀ w, w ∈ S' ↔ w.under (𝓞 ℚ) ∈ S₀) ∧
      IsEuler S' (fun v => eulerFactorPolynomial (r (u v)).val.charpoly.roots) L ∧ Completes (Module.finrank ℚ K * m) S₀ T L
def Standard : Prop := ∀ (f : Form K) (S : Finset (Pl K)) (a : Pl K → Multiset ℂ), Par f S a → Critical S a ∧ AllCompletions S a ∧
  (∀ (g : Form K) b, Par g S b → Critical S (fun v => ten (a v) (b v)) ∧ AllCompletions S fun v => ten (a v) (b v)) ∧
  ∃ (T : Multiset ℝ) (L : ℂ → ℂ), IsEuler S (fun v => eulerFactorPolynomial (a v)) L ∧ (T = 0 ∨ ∃ u : ℝ, T = {u} ∧ f.n = 1 ∧ ∀ v ∉ S, a v = {qs v (-(u * I))}) ∧
    (IsTotallyReal K → Completes f.n S T L) ∧ ∀ S₀ : Finset (Pl ℚ), (∀ w, w ∈ S ↔ w.under (𝓞 ℚ) ∈ S₀) → (∀ w ∉ S, w.asIdeal.ramificationIdx (𝓞 ℚ) = 1) →
      Completes (Module.finrank ℚ K * f.n) S₀ T L
def LiftsAndGrandRiemann : Prop := Lifts K ∧ Grand K ∧ Standard K

def GrandRiemannOfPremises : Prop :=
  FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
    FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) → Realised Q →
      LiftsAndGrandRiemann ℚ ∧ LiftsAndGrandRiemann GaussianRationalField ∧
      (∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], WeakInduction ℚ K → WeakBaseChange ℚ K → LiftsAndGrandRiemann K) ∧
      (PrimeSteps → ∀ (K : Type) [Field K] [NumberField K], (Tower K → Standard K) ∧ ∀ [IsGalois ℚ K], Group.IsSolvable Gal(K/ℚ) → LiftsAndGrandRiemann K)

end GeneralLinearForms.Link
