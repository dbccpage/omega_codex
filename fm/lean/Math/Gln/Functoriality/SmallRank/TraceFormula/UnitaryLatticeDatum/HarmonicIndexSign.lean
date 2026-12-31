import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspidalUnitaryRepresentation
open scoped Matrix Topology Kronecker
open MeasureTheory Matrix
open LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace HarmonicCochainDegreeSign
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ]
  (g : Glob G Gf) {S : Sym G A ι κ} (w : S.CoefficientSystem δ)

theorem I0_eq (hθ : ∀ x, g.θ x = x) {I₀} (h : SimpleTraceFormula.IsCompositionOperator g.𝒩 g.hD g.θ I₀) (v : g.π.E) : I₀ v = v := by
  have : (I₀.toContinuousLinearEquiv : g.π.E →L[ℂ] g.π.E) = 1 := ContinuousLinearMap.ext fun v =>
    (EisensteinContinuation.N.denseRange_jH (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant g.hD)).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun f =>
      h.fn f f (by funext x; simp [hθ])
  exact congrArg (fun T : g.π.E →L[ℂ] g.π.E => T v) this

theorem sθ_apply (hs : S.s = 1) (hI : w.I = 1) {E : Type} [AddCommGroup E] [Module ℂ E] (M : E →ₗ[ℂ] E)
    (c : Finset ι × δ → E) (p : Finset ι × δ) : w.sθ M c p = ((-1 : ℂ) ^ p.1.card) • M (c p) := by
  simp only [Sym.CoefficientSystem.sθ, matrixTensorOperator, LinearMap.coe_mk, AddHom.coe_mk, hs, hI, one_smul, Lam_one, mul_one, exteriorParityMatrix]
  rw [Finset.sum_eq_single p]
  · simp [kroneckerMap_apply, diagonal_apply_eq]
  · intro q _ hq
    rw [kroneckerMap_apply]
    rcases p with ⟨P, a⟩; rcases q with ⟨Q, b⟩
    by_cases e : P = Q
    · subst e
      have : a ≠ b := fun h => hq (by rw [h])
      simp [one_apply_ne this]
    · simp [Matrix.map_apply, diagonal_apply_ne _ e]
  · simp

theorem I_eq (hθ : ∀ x, g.θ x = x) (hs : S.s = 1) (hI : w.I = 1) {M i I} (h : IsHarm g w (1 : G) M i I) (D : ℕ)
    (hD : ∀ y p, p.1.card ≠ D → i y p = 0) : I = ((-1 : ℂ) ^ D) • (1 : Module.End ℂ M.Y) := by
  obtain ⟨I₀, hI₀, hact⟩ := h.act
  ext y
  apply h.inj
  funext p
  rw [hact y, sθ_apply w hs hI]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, map_one, LinearMap.smul_apply,
    Module.End.one_apply, map_smul, Pi.smul_apply]
  by_cases e : p.1.card = D
  · rw [e]; congr 1
    exact I0_eq g hθ hI₀ _
  · rw [hD y p e]; simp
end HarmonicCochainDegreeSign
end UnitaryBaseChange
