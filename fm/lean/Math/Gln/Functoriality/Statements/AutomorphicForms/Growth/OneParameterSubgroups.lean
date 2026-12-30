import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.Pair
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
structure Flow (y : ℝ → GK K n) : Prop where
  add : ∀ s t, y (s + t) = y s * y t
  cont : Continuous y
  fin : ∀ t, (y t).2 = 1
  dif : DifferentiableAt ℝ (fun t => rI (y t).1) 0
theorem mat_diff {𝕜 : Type} [RCLike 𝕜] {M : ℝ → SquareMatrix₇ n 𝕜} (h : ∀ a b, DifferentiableAt ℝ (fun t => M t a b) 0) :
    DifferentiableAt ℝ M 0 := by
  let L : (Fin n → Fin n → 𝕜) →L[ℝ] SquareMatrix₇ n 𝕜 := LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  have d : DifferentiableAt ℝ (fun t => fun a b => M t a b) 0 :=
    differentiableAt_pi.2 fun a => differentiableAt_pi.2 fun b => h a b
  exact L.differentiableAt.comp 0 d
theorem single_diff {𝕜 W : Type} [RCLike 𝕜] [DecidableEq W] {c : ℝ → GLFin n 𝕜} (h : ∀ a b, DifferentiableAt ℝ (fun t => (c t).val a b) 0)
    (w w' : W) : DifferentiableAt ℝ (fun t => ((Pi.mulSingle w (c t) : W → GLFin n 𝕜) w').val) 0 := by
  by_cases e : w' = w
  · subst e
    simp only [Pi.mulSingle_eq_same]
    exact mat_diff h
  · simp only [Pi.mulSingle_eq_of_ne e]
    exact differentiableAt_const _
theorem differentiableAt_realPlace_curve (w : RP K) {c : ℝ → GLFin n ℝ} (h : ∀ a b, DifferentiableAt ℝ (fun t => (c t).val a b) 0) :
    DifferentiableAt ℝ (fun t => rI (jR w (c t) : GK K n).1) 0 :=
  DifferentiableAt.prodMk (differentiableAt_pi.2 fun w' => single_diff h w w')
    (differentiableAt_const (fun _ => (1 : SquareMatrix₇ n ℂ)))
theorem differentiableAt_complexPlace_curve (w : CP K) {c : ℝ → GLFin n ℂ} (h : ∀ a b, DifferentiableAt ℝ (fun t => (c t).val a b) 0) :
    DifferentiableAt ℝ (fun t => rI (jC w (c t) : GK K n).1) 0 :=
  DifferentiableAt.prodMk (differentiableAt_const (fun _ => (1 : SquareMatrix₇ n ℝ)))
    (differentiableAt_pi.2 fun w' => single_diff h w w')
theorem continuous_generalLinear_conj : Continuous (cj n) :=
  Units.continuous_map (f := ((starRingEnd ℂ).mapMatrix : SquareMatrix₇ n ℂ →+* SquareMatrix₇ n ℂ).toMonoidHom)
    (Continuous.matrix_map continuous_id continuous_conj)
theorem flow_all : AtI (K := K) (n := n) fun _ _ j => ∀ X, Flow fun t => j (matrixExpGL X t) := by
  refine ⟨fun w X => ⟨fun s t => ?_, ?_, fun t => rfl, ?_⟩, fun w => ⟨fun X => ⟨fun s t => ?_, ?_, fun t => rfl, ?_⟩,
    fun X => ⟨fun s t => ?_, ?_, fun t => rfl, ?_⟩⟩⟩
  · rw [AutomorphicRepresentationsGL.Loc.expG_add, map_mul]
  · exact (((continuous_mulSingle w).comp (AutomorphicRepresentationsGL.Loc.continuous_expG X)).prodMk continuous_const).prodMk continuous_const
  · exact differentiableAt_realPlace_curve w fun a b => (AutomorphicRepresentationsGL.Loc.exp_deriv X 0 a b).differentiableAt
  · rw [AutomorphicRepresentationsGL.Loc.expG_add, map_mul]
  · exact (continuous_const.prodMk ((continuous_mulSingle w).comp (AutomorphicRepresentationsGL.Loc.continuous_expG X))).prodMk continuous_const
  · exact differentiableAt_complexPlace_curve w fun a b => (AutomorphicRepresentationsGL.Loc.exp_deriv X 0 a b).differentiableAt
  · rw [AutomorphicRepresentationsGL.Loc.expG_add, map_mul]
  · exact (continuous_const.prodMk ((continuous_mulSingle w).comp (continuous_generalLinear_conj.comp (AutomorphicRepresentationsGL.Loc.continuous_expG X)))).prodMk
      continuous_const
  · exact differentiableAt_complexPlace_curve w (c := fun t => cj n (matrixExpGL X t)) fun a b => (AutomorphicRepresentationsGL.Loc.exp_deriv X 0 a b).star.differentiableAt
variable {y : ℝ → GK K n} {φ : GK K n → ℂ}
theorem Flow.zero (h : Flow y) : y 0 = 1 := by
  have := h.add 0 0
  rw [add_zero] at this
  exact (mul_eq_left.1 this.symm)
theorem Flow.d0 (h : Flow y) (hs : RankinSelbergTheory.Sm φ) (g) : DifferentiableAt ℝ (fun t => φ (g * y t)) 0 := by
  have e : (fun t => φ (g * y t)) = RankinSelbergTheory.lc φ g ∘ fun t => rI (y t).1 := funext fun t => by
    simp only [Function.comp, RankinSelbergTheory.A1.localChart_matrixRealisation]
    rw [← h.fin t]
  rw [e]
  exact DifferentiableAt.comp (f := fun t => rI (y t).1) 0 ((RankinSelbergTheory.A1.Sm.at hs g (y 0).1).differentiableAt (by simp)) h.dif
theorem Flow.der (h : Flow y) (hs : RankinSelbergTheory.Sm φ) (g) (s : ℝ) :
    HasDerivAt (fun t => φ (g * y t)) (deriv (fun t => φ (g * y s * y t)) 0) s := by
  have d := (h.d0 hs (g * y s)).hasDerivAt
  have d2 := HasDerivAt.comp_sub_const s s (f := fun t => φ (g * y s * y t)) (by rw [sub_self]; exact d)
  refine d2.congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp only [mul_assoc, ← h.add, add_sub_cancel]
end AutomorphicRepComparison.Pair
