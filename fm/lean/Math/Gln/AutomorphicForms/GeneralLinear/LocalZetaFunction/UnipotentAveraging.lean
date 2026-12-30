import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TruncatedZetaOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

section
variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}
def lr (g : GL (Fin (n + 1)) (v.adicCompletion k)) (b : Fin (n + 1)) : v.adicCompletion k := g.val (Fin.last n) b
def IsUnipotentRadicalInvariant (F : GL (Fin (n + 1)) (v.adicCompletion k) → ℂ) : Prop := ∀ (x : Fin n → v.adicCompletion k) g, F (col n x * g) = F g
def Nst (j : ℕ) (ε : ℝ) (g : GL (Fin (n + 1)) (v.adicCompletion k)) : Prop := ∃ l : Fin (n + 1), j ≤ l.val ∧ ∀ i : Fin (n + 1), i.val < j → ‖lr g i‖ ≤ ε * ‖lr g l‖
def Van (j : ℕ) (ε : ℝ) (F : GL (Fin (n + 1)) (v.adicCompletion k) → ℂ) : Prop := ∀ g, Nst j ε g → F g = 0
def IsRowUnipotent (j : ℕ) (y : GL (Fin (n + 1)) (v.adicCompletion k)) : Prop := Uni y ∧ ∀ a b : Fin (n + 1), a ≠ b → a.val + 1 ≠ j → y.val a b = 0
end

def LastRowUnipotentIdentity : Prop := ∀ (R : Type) [Field R] (n j : ℕ) (g : GL (Fin (n + 1)) R) (d : GL (Fin (n + 1)) R) (τ : R) (hj : j < n + 1), 0 < j → (∀ i : Fin (n + 1), i.val < j → g.val (Fin.last n) i = 0) →
  g.val (Fin.last n) ⟨j, hj⟩ ≠ 0 → (∀ a b : Fin (n + 1), d.val a b = (if a = b then 1 else 0) + if a.val + 1 = j ∧ j ≤ b.val then τ * g.val (Fin.last n) b / g.val (Fin.last n) ⟨j, hj⟩ else 0) →
  ∃ x : Fin n → R, g * d = col n x * g
def St_cs1 : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n j : ℕ) χ ρ (t : v.adicCompletion k) (ε : ℝ), Chr χ ρ → 0 < j → j ≤ n → t ≠ 0 → 0 < ε →
  ∃ (m : GL (Fin (n + 1)) (v.adicCompletion k) →₀ ℂ) (t' : v.adicCompletion k) (ε' : ℝ), t' ≠ 0 ∧ 0 < ε' ∧ (∀ y ∈ m.support, IsRowUnipotent j y) ∧ (m.sum fun y c => c * χ (sup 0 y)) = 1 ∧
    ∀ F, IsUnipotentRadicalInvariant F → HasLevelAlong v (MonoidHom.id _) t F → Van (j + 1) ε F → HasLevelAlong v (MonoidHom.id _) t' (act m F) ∧ Van j ε' (act m F)
def St_cs : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) χ ρ (t : v.adicCompletion k), Chr χ ρ → t ≠ 0 →
  ∃ (m : GL (Fin (n + 1)) (v.adicCompletion k) →₀ ℂ) (t' : v.adicCompletion k) (ε' : ℝ), t' ≠ 0 ∧ 0 < ε' ∧ (∀ y ∈ m.support, Uni y) ∧ (m.sum fun y c => c * χ (sup 0 y)) = 1 ∧
    ∀ F, IsUnipotentRadicalInvariant F → HasLevelAlong v (MonoidHom.id _) t F → IsUnipotentRadicalInvariant (act m F) ∧ HasLevelAlong v (MonoidHom.id _) t' (act m F) ∧ Van 1 ε' (act m F)

end GeneralLinearForms.LocalZetaFunction
