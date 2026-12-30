import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealCalculus.InverseSmooth
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.EntireFamilies.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.DifferentiationUnderIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives

variable {n : ℕ}

def xt (f : GL (Fin n) ℝ → ℂ) (y : V n) : ℂ := if h : y ∈ U n then f (un y h) else 0

theorem extension_apply_of_mem (f : GL (Fin n) ℝ → ℂ) (y : V n) (hy : y ∈ U n) : xt f y = f (un y hy) := dif_pos hy

theorem extension_apply_entries (f : GL (Fin n) ℝ → ℂ) (h : GL (Fin n) ℝ) : xt f (vl h) = f h := by
  rw [extension_apply_of_mem f _ (mem_U h), toUnit_entries]

theorem rep_extension_of_smooth {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) : Rep f (xt f) := by
  obtain ⟨Φ, H⟩ := rep_one hf
  exact ⟨H.sm.congr fun y hy => by rw [extension_apply_of_mem f y hy, H.eq, entries_toUnit], fun h => (extension_apply_entries f h).symm⟩

theorem wd_app (w w' : List (Fin n × Fin n)) (f : GL (Fin n) ℝ → ℂ) : wd w (wd w' f) = wd (w ++ w') f := by
  simp [wd, List.foldr_append]

theorem smooth_wordDeriv₃ {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (w : List (Fin n × Fin n)) : IsSmoothOnRealGroup (wd w f) := by
  induction w with
  | nil => exact hf
  | cons p w ih => exact smooth_elemDeriv ih p.1 p.2

theorem hasFDerivAt_extension {f : GL (Fin n) ℝ → ℂ} (hf : IsSmoothOnRealGroup f) (y : V n) (hy : y ∈ U n) :
    HasFDerivAt (xt f) (∑ c, ∑ d, xt (wd [(c, d)] f) y • el y c d) y := by
  have H := rep_extension_of_smooth hf
  have h1 : HasFDerivAt (xt f) (fderiv ℝ (xt f) y) y := (H.diff (un y hy)).hasFDerivAt
  convert h1 using 1
  refine ContinuousLinearMap.ext fun Y => ?_
  have h2 : fderiv ℝ (xt f) y Y = _ := H.expand (un y hy) (Matrix.of Y)
  rw [h2]
  simp only [_root_.sum_apply, _root_.smul_apply, inverseMulEntry_apply, extension_apply_of_mem _ y hy, smul_eq_mul, Matrix.mul_apply, toUnit_inv_apply]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [mul_comm]; rfl

structure Hy {X : Type} [MeasurableSpace X] (μ : Measure X) (F : X → GL (Fin n) ℝ → ℂ) : Prop where
  sm : ∀ x, IsSmoothOnRealGroup (F x)
  ms : ∀ w g, AEStronglyMeasurable (fun x => wd w (F x) g) μ
  bd : ∀ w (C : ℝ), ∃ b, Integrable b μ ∧ ∀ x g, HasEntriesBoundedBy C g → ‖wd w (F x) g‖ ≤ b x

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {F : X → GL (Fin n) ℝ → ℂ}

theorem Hy.wd (H : Hy μ F) (w : List (Fin n × Fin n)) : Hy μ fun x => wd w (F x) :=
  ⟨fun x => smooth_wordDeriv₃ (H.sm x) w, fun w' g => by simp only [wd_app]; exact H.ms _ g,
    fun w' C => by simp only [wd_app]; exact H.bd _ C⟩

theorem Hy.int (H : Hy μ F) (w : List (Fin n × Fin n)) (g : GL (Fin n) ℝ) : Integrable (fun x => ConverseTheoremPreliminaries.wd w (F x) g) μ := by
  obtain ⟨C, hC⟩ := GeneralLinearForms.GodementJacquet.ConvolutionEquivariantMap.exists_entryBound₄ g
  obtain ⟨b, hb, h⟩ := H.bd w C
  exact hb.mono' (H.ms w g) (Eventually.of_forall fun x => h x g hC)

theorem extension_integral (F : X → GL (Fin n) ℝ → ℂ) : (xt fun g => ∫ x, F x g ∂μ) = fun y => ∫ x, xt (F x) y ∂μ := by
  funext y
  by_cases hy : y ∈ U n
  · simp only [extension_apply_of_mem _ y hy]
  · simp [xt, hy]

theorem fd_int (H : Hy μ F) (h : GL (Fin n) ℝ) : HasFDerivAt (xt fun g => ∫ x, F x g ∂μ)
    (∑ c, ∑ d, (∫ x, ConverseTheoremPreliminaries.wd [(c, d)] (F x) h ∂μ) • el (vl h) c d) (vl h) := by
  obtain ⟨C, hC⟩ := nb h
  choose b hbi hb using fun q : Fin n × Fin n => H.bd [q] C
  rw [extension_integral]
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (F := fun y x => xt (F x) y)
    (F' := fun y x => ∑ c, ∑ d, xt (ConverseTheoremPreliminaries.wd [(c, d)] (F x)) y • el y c d) (x₀ := vl h)
    (s := {y | ∃ hy : y ∈ U n, HasEntriesBoundedBy C (un y hy)}) (bound := fun x => ∑ c, ∑ d, b (c, d) x * (n * C)) hC ?_ ?_ ?_ ?_ ?_ ?_
  · have hE : (∫ x, ∑ c, ∑ d, xt (ConverseTheoremPreliminaries.wd [(c, d)] (F x)) (vl h) • el (vl h) c d ∂μ) =
        ∑ c, ∑ d, (∫ x, ConverseTheoremPreliminaries.wd [(c, d)] (F x) h ∂μ) • el (vl h) c d := by
      simp only [extension_apply_entries]
      rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => (H.int [(c, d)] h).smul_const _]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_finsetSum _ fun d _ => (H.int [(c, d)] h).smul_const _]
      exact Finset.sum_congr rfl fun d _ => integral_smul_const _ _
    rw [hE] at key
    exact key
  · refine hC.mono fun y hy => ?_
    obtain ⟨hy, -⟩ := hy
    simp only [extension_apply_of_mem _ y hy]
    exact H.ms [] (un y hy)
  · simp only [extension_apply_entries]
    exact H.int [] h
  · simp only [extension_apply_entries]
    exact Finset.aestronglyMeasurable_fun_sum _ fun c _ => Finset.aestronglyMeasurable_fun_sum _ fun d _ =>
      (H.ms [(c, d)] h).smul_const _
  · refine Eventually.of_forall fun x y hy => ?_
    obtain ⟨hy, hB⟩ := hy
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_))
    rw [norm_smul, extension_apply_of_mem _ y hy]
    have h1 := hb (c, d) x _ hB
    exact mul_le_mul h1 (norm_inverseMulEntry_le y c d C fun e => by rw [← toUnit_inv_apply y hy]; exact (hB c e).2) (norm_nonneg _)
      ((norm_nonneg _).trans h1)
  · exact integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => (hbi (c, d)).mul_const _
  · refine Eventually.of_forall fun x y hy => ?_
    obtain ⟨hy, -⟩ := hy
    exact hasFDerivAt_extension (H.sm x) y hy

end GeneralLinearForms.GodementJacquet.DifferentiationUnderIntegral
