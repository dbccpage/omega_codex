import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.Eigenfunctionals.AbstractExtension
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.Eigenfunctionals.RightAction
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenfunctionalExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {v : Pl k}

theorem integ (hclsp : LocalZetaFunction.ClassClosedUnderSpan) (hipT : ClassAdmissibility.ClassInnerProductProperties) {f : Form k} {ψ₀ ξ : G k f.n → ℂ} (h0 : InCuspidalClass f ψ₀) (hξ : InCuspidalClass f ξ) (x : spn {v} ψ₀) :
    Integrable (fun g => x.1 g * conj (ξ g)) (mu0 k f.n) := by
  by_cases e : x.1 = 0
  · simp [e]
  · simpa using (hipT k f x.1 ξ (hclsp k f ψ₀ x.1 {v} h0 x.2 e) hξ).1 1

def lam (hclsp : LocalZetaFunction.ClassClosedUnderSpan) (hipT : ClassAdmissibility.ClassInnerProductProperties) {f : Form k} {ψ₀ ξ : G k f.n → ℂ} (h0 : InCuspidalClass f ψ₀) (hξ : InCuspidalClass f ξ) : spn {v} ψ₀ →ₗ[ℂ] ℂ where
  toFun x := ip x.1 ξ
  map_add' x y := by
    show ∫ g, (x.1 g + y.1 g) * conj (ξ g) ∂mu0 k f.n = _
    simp only [add_mul]
    exact integral_add (integ hclsp hipT h0 hξ x) (integ hclsp hipT h0 hξ y)
  map_smul' a x := by
    show ∫ g, (a * x.1 g) * conj (ξ g) ∂mu0 k f.n = _
    simp only [mul_assoc]
    exact integral_const_mul _ _

theorem innerFunctional_iwahoriSet_invariant (hclsp : LocalZetaFunction.ClassClosedUnderSpan) (hipT : ClassAdmissibility.ClassInnerProductProperties) {f : Form k} {ψ₀ ξ : G k f.n → ℂ} (h0 : InCuspidalClass f ψ₀) (hξ : InCuspidalClass f ξ) (hiw : IsIwahoriFixed v ξ)
    (C : AdelicGLComponentProperties k f.n) : ∀ κ ∈ IwahoriSet₃ v f.n, ∀ x : spn {v} ψ₀, lam hclsp hipT h0 hξ (rho C ψ₀ κ x) = lam hclsp hipT h0 hξ x := by
  intro κ hκ x
  by_cases e : x = 0
  · rw [e, map_zero]
  · have e' : x.1 ≠ 0 := fun h => e (Subtype.ext h)
    have := (hipT k f x.1 ξ (hclsp k f ψ₀ x.1 {v} h0 x.2 e') hξ).2.1 (finitePlaceEmbedding v κ)
    show ip (fun g => x.1 (g * finitePlaceEmbedding v κ)) ξ = ip x.1 ξ
    rw [this]; congr 1; funext g
    have := hiw κ hκ.1 hκ.2 (g * (finitePlaceEmbedding v κ)⁻¹)
    rw [← this]; simp

theorem lev_ex (hclsp : LocalZetaFunction.ClassClosedUnderSpan) {f : Form k} {ψ₀ : G k f.n → ℂ} (h0 : InCuspidalClass f ψ₀) (C : AdelicGLComponentProperties k f.n) (x : spn {v} ψ₀) :
    ∃ t0 : v.adicCompletion k, t0 ≠ 0 ∧ HasLevelAlong v (finitePlaceEmbedding v) t0 x.1 := by
  by_cases e : x.1 = 0
  · exact ⟨1, one_ne_zero, fun κ _ g => by rw [e]; rfl⟩
  · obtain ⟨_, _, M, _, hL⟩ := hclsp k f ψ₀ x.1 {v} h0 x.2 e
    exact ⟨_, level C hL⟩

theorem sum_coe {n : ℕ} (C : AdelicGLComponentProperties k n) (ψ₀ : G k n → ℂ) (ξ' : spn {v} ψ₀) (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) :
    (m.sum fun x a => a • rho C ψ₀ x ξ').1 = fun g => m.sum fun x a => a * ξ'.1 (g * finitePlaceEmbedding v x) := by
  funext g
  simp only [Finsupp.sum]
  rw [Submodule.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun x _ => rfl

end GeneralLinearForms.Proofs₂.EigenfunctionalExtension
