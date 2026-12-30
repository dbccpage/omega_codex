import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.StepStatements
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.GrandRiemannHypothesisStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArtinType.Lemmas
import Gln.GaussianModel.AllRanks.Statement

open NumberField Complex RamanujanSelberg
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements
open GeneralLinearForms.Local (lr)
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)

def Whole {k : Type} [Field k] [NumberField k] (γ : Sys k) (l : Multiset ℂ) (T : Multiset ℝ) : Prop := (∀ v, ∀ z ∈ lr γ v, ‖z‖ ≤ 1) ∧
  ∃ (μ : Multiset ℂ) (N : ℝ) (ε : ℂ) (Λ : ℂ → ℂ), Artin.Match l μ ∧ (∀ m ∈ μ, 0 ≤ m.re) ∧ 0 < N ∧ ‖ε‖ = 1 ∧ Differentiable ℂ Λ ∧
    (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧ (∀ s, Λ s = 0 → s.re = 1 / 2) ∧ ∀ s : ℂ, 1 < s.re → HasProd (fun v => (eulerFactorPolynomial (lr γ v) (qs v s))⁻¹)
      (Λ s * (μ.map fun m => (Gammaℝ (s + m))⁻¹).prod / ((N : ℂ) ^ (s / 2) * (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod))

variable (K : Type) [Field K] [NumberField K]
def CompletedRiemannHypothesisSystems : Prop := ∀ (γ : Sys K) L, IsWeaklyAutomorphic γ → HasIsobaricInfinitesimalCharacter₂ γ L → ∃ T, Whole γ (∑ τ, L τ) T
def CompletedRiemannHypothesisForms : Prop := ∀ (f : Form K) (S : Finset (Pl K)) (a : Sys K), Par f S a → ∃ (L : (K →+* ℂ) → Multiset ℂ) (T : Multiset ℝ),
  HasIsobaricInfinitesimalCharacter₂ a L ∧ (∀ τ, (L τ).card = f.n ∧ ∀ l, HasInfinitesimalCharacter τ f.φ l → l = L τ) ∧ Whole a (∑ τ, L τ) T ∧ (∀ v, (lr a v).card ≤ f.n ∧ ∀ x, Sat v f.φ x → lr a v = x) ∧
  (T = 0 ∨ ∃ u : ℝ, T = {u} ∧ f.n = 1 ∧ ∀ v ∉ S, a v = {qs v (-(u * I))}) ∧ ∃ E, IsEuler S (fun v => eulerFactorPolynomial (a v)) E ∧ Completes f.n S T E
def CompletedRiemannHypothesisPairs : Prop := ∀ (f g : Form K) (S : Finset (Pl K)) (a b : Sys K) A B, Par f S a → Par g S b → HasIsobaricInfinitesimalCharacter₂ a A → HasIsobaricInfinitesimalCharacter₂ b B →
  (∃ T, Whole (fun v => ten (a v) (b v)) (∑ τ, (A τ).bind fun z => (B τ).map (z + ·)) T) ∧
  ∀ v x y, Sat v f.φ x → Sat v g.φ y → lr (fun v => ten (a v) (b v)) v = ten x y
def CompletedRiemannHypothesisLifts : Prop := ∀ (s : ℕ) (f : Fin s → Form K) (m : ℕ) (r : Param (UnitaryGroupProduct fun i => (f i).n) m) (S : Finset (Pl K)) (u : Pl K → UnitaryGroupProduct fun i => (f i).n),
  (∀ v ∉ S, SatAt f v (u v)) → (∃ L T, HasIsobaricInfinitesimalCharacter₂ (fun v => (r (u v)).val.charpoly.roots) L ∧ Whole (fun v => (r (u v)).val.charpoly.roots) (∑ τ, L τ) T) ∧
  ∀ v U, SatAt f v U → lr (fun v => (r (u v)).val.charpoly.roots) v = (r U).val.charpoly.roots

def CompletedRiemannHypothesisOfPartial : Prop := FormsOfAllRanks.Statement.RiemannHypothesis → FormsOfAllRanks.Statement.RankOne → Main.Everywhere ℚ →
  ∀ (K : Type) [Field K] [NumberField K], Main.Unramified K → WeakInduction ℚ K →
    CompletedRiemannHypothesisSystems K ∧ CompletedRiemannHypothesisForms K ∧ (Main.Products K → CompletedRiemannHypothesisPairs K) ∧ (ExactLifts K → CompletedRiemannHypothesisLifts K)

end GeneralLinearForms.Link
