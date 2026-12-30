import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Statement
import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Converse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.Arcs (HasRoots Growth)
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv)

def Gen (h : ℕ) (a : Multiset ℂ) : Prop := ∀ n (α : Fin n → ℂ), Finset.univ.val.map α = a →
  ∀ κ : Fin n → ℤ, κ ≠ 0 → ∑ i, κ i = 0 → (∀ i, |κ i| ≤ h) → ∏ i, α i ^ κ i ≠ 1

def SupercuspidalConverseTheorem [AdeleTopologyProperties ℚ] : Prop := Main.Unramified ℚ → ∀ n ≥ 1, ∃ m > n, ∀ (h : ℕ) (u w : Pl ℚ), u ≠ w → ∃ S₀ : Finset (Pl ℚ), ∀ S ⊇ S₀, ∀ a : ℕ → Pl ℚ → ℂ,
  (∀ i v, ‖a i v‖ = if v ∈ S then 0 else 1) →
  (∀ θ > (1 : ℝ), ∀ᶠ k in atTop, ∃ C, ∀ (f : Form ℚ) β, f.n = m → Eigen f → (∃ δ ϖ, HasAddCharConductorMaximalIdeal u δ ∧ Unif u ϖ ∧ Eqv u δ ϖ f.φ) →
    (∃ b, Sat w f.φ b ∧ Gen h b) → HasRoots f β → Growth (fun i v => conj (a i v)) n θ k C β) →
  IsWeaklyAutomorphic fun v => (Multiset.range n).map (a · v)

end GeneralLinearForms.Converse
