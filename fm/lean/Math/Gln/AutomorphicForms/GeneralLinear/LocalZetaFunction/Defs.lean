import Gln.AutomorphicForms.GeneralLinear.WhittakerRays.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

section
variable {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} {H : Type} [Group H]
def PrincipalCongruenceSubgroup₉ (n : ℕ) (t : v.adicCompletion k) : Set (GL (Fin n) (v.adicCompletion k)) := {κ | κ ∈ KO v n ∧ ∀ a b, ‖(κ.val - 1) a b‖ ≤ ‖t‖}
def HasLevelAlong (j : GL (Fin n) (v.adicCompletion k) →* H) (t : v.adicCompletion k) (Φ : H → ℂ) : Prop := ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, ∀ g, Φ (g * j κ) = Φ g
variable {v}
structure Chr (χ : v.adicCompletion k → ℂ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  add : ∀ x y, χ (x + y) = χ x * χ y
  one : ∀ x, ‖x‖ ≤ ρ → χ x = 1
  non : ∀ x, ρ < ‖x‖ → ∃ y, ‖y‖ ≤ 1 ∧ χ (x * y) ≠ 1
def TruncatedTraceCharacter (χ : v.adicCompletion k → ℂ) (Λ : Set (Mx n (v.adicCompletion k))) : Mx n (v.adicCompletion k) → ℂ := fun x => if x ∈ Λ then χ (of x).trace else 0
def Big (t : v.adicCompletion k) (ρ : ℝ) (Λ : Set (Mx n (v.adicCompletion k))) : Prop := MeasurableSet Λ ∧ Bornology.IsBounded Λ ∧
  (∀ x ∈ Λ, ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, of.symm (of x * κ.val) ∈ Λ) ∧ ∀ x, ‖t‖ * ‖x‖ ≤ ρ → x ∈ Λ
def restrictToDetValuation (e : ℤ) (Ψ : Mx n (v.adicCompletion k) → ℂ) : Mx n (v.adicCompletion k) → ℂ := fun x => if Valued.v (of x).det = WithZero.exp (-e) then Ψ x else 0
def LocalMatrixIntegral (μ : Measure (v.adicCompletion k)) (j : GL (Fin n) (v.adicCompletion k) →* H) (Ψ : Mx n (v.adicCompletion k) → ℂ) (Φ : H → ℂ) (g : H) : ℂ :=
  ∫ x, ex0 (fun y => Φ (g * j y)) x * Ψ x ∂muM μ n n
end

end GeneralLinearForms.LocalZetaFunction
