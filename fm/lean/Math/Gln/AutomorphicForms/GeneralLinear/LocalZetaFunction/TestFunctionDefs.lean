import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.RationalFunction
import Gln.AutomorphicForms.GeneralLinear.MatrixZetaIntegrals.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals

section
variable {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ}
def IsCongruenceBiInvariant (t : v.adicCompletion k) (Ψ : Mx n (v.adicCompletion k) → ℂ) : Prop := ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, ∀ x, Ψ (of.symm (κ.val * of x)) = Ψ x ∧ Ψ (of.symm (of x * κ.val)) = Ψ x
def LocalMatrixFourierTransform₂ (μ : Measure (v.adicCompletion k)) (Ψ : Mx n (v.adicCompletion k) → ℂ) (y : Mx n (v.adicCompletion k)) : ℂ := ∫ x, Ψ x * conj (psi (ev v (∑ a, ∑ b, x a b * y a b))) ∂muM μ n n
def ConjTransposeFourierTransform (μ : Measure (v.adicCompletion k)) (Ψ : Mx n (v.adicCompletion k) → ℂ) (y : Mx n (v.adicCompletion k)) : ℂ := conj (LocalMatrixFourierTransform₂ v μ Ψ fun a b => y b a)
def mv (x : Fin (n * n) → Ad k) : Mx n (v.adicCompletion k) := fun a b => pv v (x (finProdFinEquiv (a, b)))
def gluing₂ (Ψ : Mx n (v.adicCompletion k) → ℂ) (Θ : (Fin (n * n) → Ad k) → ℂ) (x : Fin (n * n) → Ad k) : ℂ := Ψ (mv v x) * Θ x
def Nov (Θ : (Fin (n * n) → Ad k) → ℂ) : Prop := ∀ x x', pinf ∘ x = pinf ∘ x' → (∀ u ≠ v, ∀ i, pv u (x i) = pv u (x' i)) → Θ x = Θ x'
def ThV (T : Finset (Pl k)) (N a : (Ad k)ˣ) (b : (Fin (n * n) → EE k) → ℝ) (x : Fin (n * n) → Ad k) : ℂ :=
  if ∀ u ≠ v, ∀ i, ‖pv u (x i - MatrixZetaIntegrals.vec 1 i)‖ ≤ ‖pv u N.val‖ then b (pinf ∘ x) * conj (psi (∑ u ∈ T, ev u (pv u (a.val * ((x - MatrixZetaIntegrals.vec 1) ⬝ᵥ MatrixZetaIntegrals.vec 1))))) else 0
def CongruenceSetAt (n : ℕ) (t : v.adicCompletion k) : Set (G k n) := {y | gv v y ∈ PrincipalCongruenceSubgroup₉ v n t}
def LevelPartOfTranslateSpan (M : (Ad k)ˣ) (φ : G k n → ℂ) : Set (G k n → ℂ) := {ψ | ψ ∈ spn {v} φ ∧ Lev {v} M ψ}
def IsSimpleVector (M : (Ad k)ˣ) (φ : G k n → ℂ) : Prop := Lev {v} M φ ∧ ∀ ψ ∈ LevelPartOfTranslateSpan v M φ, ψ ≠ 0 → φ ∈ spn {v} ψ
def Rep (n : ℕ) (t : ℤ → ℂ) (P Q : ℂ[X]) : Prop := Q ≠ 0 ∧ ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → HasSum (fun e => Q.eval (qs v s) * (qe v n s e * t e)) (P.eval (qs v s))
variable [AdeleTopologyProperties k]
def tc (μ : Measure (v.adicCompletion k)) (Ψ : Mx n (v.adicCompletion k) → ℂ) (φ : G k n → ℂ) (e : ℤ) : ℂ := TranslatedInnerProduct (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) φ) φ 1
end
def Au {k : Type} [Field k] [NumberField k] {n : ℕ} (ω : (Ad k)ˣ → ℂ) (a : G k n → ℂ) : Prop := Bc a ∧ IsInvariantRationalUnipotentFromRow n a ∧ ∀ z g, a (blockScalarDiagonal n z * g) = ω z * a g

end GeneralLinearForms.LocalZetaFunction
