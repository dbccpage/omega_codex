import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.Symbol
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.SmoothKernels

noncomputable section

namespace FormsAsCovers.Infinity.Tail

open Newton MeasureTheory
open scoped ContDiff

variable {n : ℕ} {F : Flat n → ExteriorFockSpace (Idx n)}

def laplace (F : Flat n → ExteriorFockSpace (Idx n)) (v : Flat n) : ExteriorFockSpace (Idx n) :=
  ∑ a, wirtingerDeriv false (fun w => wirtingerDeriv true F w (Pi.single a 1)) v (Pi.single a 1)

lemma contDiff_wirtinger (f : ContDiff ℝ ∞ F) (e u) : ContDiff ℝ ∞ fun v => wirtingerDeriv e F v u :=
  contDiff_iff_contDiffAt.2 fun _ => contDiffAt_wirtinger f.contDiffAt e u

theorem exists_newton (n) : ∃ (G : Kernel n (ℝ × Flat n)) (φ : Bump n), G.IsRound ∧
    ∀ F : Flat n → ExteriorFockSpace (Idx n), ContDiff ℝ ∞ F → ∫ a, G.φ a • laplace F (G.pos a) ∂G.μ = (∫ v, φ v • F v) - F 0 := by
  obtain ⟨φ, ψ, -, r, one, k⟩ := exists_radial n
  have i : Integrable ((Set.Ioc 0 1).indicator fun t : ℝ => (2 * t : ℂ)) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (Continuous.integrableOn_Ioc (by fun_prop))
  let G : Kernel n (ℝ × Flat n) := ⟨.prod volume volume, _, fun z => z.1 • z.2, inferInstance,
    i.mul_prod (g := ψ) ψ.kernel.integrable, by fun_prop, ψ.bounded.imp fun s b z h => by
      have m := Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul h)
      rw [norm_smul, Real.norm_of_nonneg m.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) m.2).trans (b _ (right_ne_zero_of_mul h))⟩
  have g {F : Flat n → ExteriorFockSpace (Idx n)} (f : Continuous F) :
      ∫ a, G.φ a • F (G.pos a) ∂G.μ = ∫ t in (0 : ℝ)..1, (2 * t : ℂ) • ∫ v, ψ v • F (t • v) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
    refine (integral_prod _ (G.integrable_smul f)).trans ?_
    simp only [G, Set.indicator_smul_apply_left, ← integral_smul, mul_smul (Set.indicator _ _ _)]
    congr 1; ext1 t; by_cases m : t ∈ Set.Ioc (0 : ℝ) 1 <;>
      simp only [Set.indicator_of_mem, Set.indicator_of_notMem, m, not_false_eq_true, zero_smul, integral_zero]
  refine ⟨G, φ, fun u o F f => ?_, fun F f => ?_⟩
  · rw [g f, g (F := fun v => F (u * v)) (by fun_prop)]
    congr 1; ext1 t; simp only [mul_smul_comm]
    exact congrArg _ (r u o (fun v => F (t • v)) (by fun_prop))
  have sl : ContDiff ℝ ∞ (laplace F) := .sum fun _ _ => contDiff_wirtinger (contDiff_wirtinger f _ _) _ _
  have sc {F : Flat n → ExteriorFockSpace (Idx n)} (f : ContDiff ℝ ∞ F) (t : ℝ) : ContDiff ℝ ∞ fun v => F (t • v) := by fun_prop
  have df {F : Flat n → ExteriorFockSpace (Idx n)} (f : ContDiff ℝ ∞ F) := f.differentiable (by simp)
  have d (t : ℝ) : HasDerivAt (fun t : ℝ => ∫ v, φ v • F (t • v)) ((2 * t : ℂ) • ∫ v, ψ v • laplace F (t • v)) t := by
    have s : ContDiff ℝ ∞ fun z : ℝ × Flat n => F (z.1 • z.2) := by fun_prop
    obtain ⟨d, e⟩ := φ.kernel.deriv_integral isOpen_univ (fun _ _ => s.contDiffAt) (x := t) trivial
    have a (v : Flat n) : φ v • fderiv ℝ (fun z : ℝ × Flat n => F (z.1 • z.2)) (t, v) (1, 0) =
        -∑ a : Period n × Bool, ψ.der (!a.2) (Pi.single a.1 1) v • wirtingerDeriv a.2 F (t • v) (Pi.single a.1 1) := by
      have l : fderiv ℝ (fun z : ℝ × Flat n => F (z.1 • z.2)) (t, v) (1, 0) =
          fderiv ℝ F (t • v) (∑ a, v a • Pi.single a 1) := by
        rw [← pi_eq_sum_univ', ← (s.differentiable (by simp) _).lineDeriv_eq_fderiv, ← (df f _).lineDeriv_eq_fderiv]
        exact congrArg (deriv · 0) (funext fun c => by simp [add_smul])
      rw [l, fderiv_eq_wirtinger_add]
      simp only [wirtinger_sum_right, wirtinger_smul_right, Fintype.sum_prod_type, k,
        Fintype.sum_bool, ← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by module
    have b (e : Bool) (u : Flat n) : ∫ v, ψ.der (!e) u v • wirtingerDeriv e F (t • v) u =
        -((t : ℂ) • ∫ v, ψ v • wirtingerDeriv false (wirtingerDeriv true F · u) (t • v) u) := by
      have s := contDiff_wirtinger f e u
      rw [← neg_eq_iff_eq_neg, ← ψ.parts (sc s t), ← integral_smul]
      congr 1; ext1 v
      rw [wirtinger_eq_of_eq_on_line (y := t • v) (w := (t : ℂ) • u) (df (sc s t) _) (df s _) (by simp [smul_comm t]), wirtinger_smul_right,
        tw_ofReal, smul_comm]
      cases e
      · simp only [wirtinger_wirtinger f.contDiffAt (differentiableAt_const u), wirtingerDeriv_const, wirtinger_zero_right, Bool.not_false,
          wirtingerSecondDeriv_symm f.contDiffAt true]
      · rfl
    convert d.hasFDerivAt.hasDerivAt using 1
    · rfl
    refine Eq.trans ?_ ((e 1).trans (integral_congr_ae (μ := volume) (.of_forall a))).symm
    rw [integral_neg, integral_finsetSum _ fun a _ => Bump.integrable _ (sc (contDiff_wirtinger f _ _) t).continuous]
    simp only [laplace, Finset.smul_sum]
    rw [integral_finsetSum _ fun a _ => Bump.integrable _ (sc (contDiff_wirtinger (contDiff_wirtinger f _ _) _ _) t).continuous]
    simp only [b, Fintype.sum_prod_type, Fintype.sum_bool, Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by module
  have c : Continuous fun t : ℝ => ∫ v, ψ v • laplace F (t • v) := continuous_iff_continuousAt.2 fun t =>
    (ψ.kernel.deriv_integral (F := fun z : ℝ × Flat n => laplace F (z.1 • z.2)) isOpen_univ
      (fun _ _ => by fun_prop) (x := t) trivial).1.continuousAt
  rw [g sl.continuous, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (Continuous.intervalIntegrable ((by fun_prop : Continuous fun t : ℝ => (2 * t : ℂ)).smul c) _ _)]
  simp only [one_smul, zero_smul, integral_smul_const, one]

end FormsAsCovers.Infinity.Tail
