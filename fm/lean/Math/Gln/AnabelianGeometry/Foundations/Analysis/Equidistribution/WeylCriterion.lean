import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace WeylCriterionTorus

open Finset Filter Topology MeasureTheory UnitAddTorus

variable {t : ℕ} {Om : ℕ → Type} [∀ n, Fintype (Om n)]

def ev (w : ∀ n, Om n → ℝ) (p : ∀ n, Om n → UnitAddTorus (Fin t)) (n : ℕ)
    (f : C(UnitAddTorus (Fin t), ℂ)) : ℂ :=
  ∑ o, (w n o : ℂ) * f (p n o)

variable {w : ∀ n, Om n → ℝ} {p : ∀ n, Om n → UnitAddTorus (Fin t)}

lemma ev_add (n : ℕ) (f g : C(UnitAddTorus (Fin t), ℂ)) : ev w p n (f + g) = ev w p n f + ev w p n g := by
  simp [ev, mul_add, Finset.sum_add_distrib]

lemma ev_sub (n : ℕ) (f g : C(UnitAddTorus (Fin t), ℂ)) : ev w p n (f - g) = ev w p n f - ev w p n g := by
  simp [ev, mul_sub, Finset.sum_sub_distrib]

lemma ev_smul (n : ℕ) (c : ℂ) (f : C(UnitAddTorus (Fin t), ℂ)) : ev w p n (c • f) = c * ev w p n f := by
  simp [ev, Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ => by ring

lemma ev_norm_le (hw0 : ∀ n o, 0 ≤ w n o) (hw1 : ∀ n, ∑ o, w n o = 1) (n : ℕ)
    (f : C(UnitAddTorus (Fin t), ℂ)) : ‖ev w p n f‖ ≤ ‖f‖ := by
  unfold ev
  calc ‖∑ o, (w n o : ℂ) * f (p n o)‖ ≤ ∑ o, ‖(w n o : ℂ) * f (p n o)‖ := norm_sum_le _ _
    _ ≤ ∑ o, w n o * ‖f‖ := by
        refine Finset.sum_le_sum fun o _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 n o)]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (hw0 n o)
    _ = ‖f‖ := by rw [← Finset.sum_mul, hw1, one_mul]

instance probUnitAddCircle : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩

example : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin t))) := inferInstance

lemma integrable_cm (f : C(UnitAddTorus (Fin t), ℂ)) : Integrable (fun x => f x) (volume : Measure (UnitAddTorus (Fin t))) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma norm_integral_cm_le (f : C(UnitAddTorus (Fin t), ℂ)) : ‖∫ x, f x‖ ≤ ‖f‖ := by
  have := norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus (Fin t))))
    (C := ‖f‖) (Eventually.of_forall fun x => f.norm_coe_le_norm x)
  simpa using this

lemma integral_fourier_ne (m : ℤ) (hm : m ≠ 0) :
    ∫ x : UnitAddCircle, fourier m x = 0 :=
  integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hm one_pos)

lemma integral_mFourier (k : Fin t → ℤ) (hk : k ≠ 0) :
    ∫ x : UnitAddTorus (Fin t), mFourier k x = 0 := by
  have h1 : (fun x : UnitAddTorus (Fin t) => mFourier k x) = fun x => ∏ i, fourier (k i) (x i) := by
    funext x; rfl
  rw [h1, integral_fintype_prod_volume_eq_prod (fun i => fun x : UnitAddCircle => fourier (k i) x)]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  exact Finset.prod_eq_zero (Finset.mem_univ i) (integral_fourier_ne (k i) hi)

theorem tendsto_ev (hw0 : ∀ n o, 0 ≤ w n o) (hw1 : ∀ n, ∑ o, w n o = 1)
    (hk : ∀ k : Fin t → ℤ, k ≠ 0 → Tendsto (fun n => ev w p n (mFourier k)) atTop (𝓝 0))
    (f : C(UnitAddTorus (Fin t), ℂ)) :
    Tendsto (fun n => ev w p n f) atTop (𝓝 (∫ x, f x)) := by
  let S : Submodule ℂ C(UnitAddTorus (Fin t), ℂ) :=
    { carrier := {f | Tendsto (fun n => ev w p n f) atTop (𝓝 (∫ x, f x))}
      add_mem' := by
        intro f g hf hg
        simp only [Set.mem_ofPred_eq] at hf hg ⊢
        simp only [ev_add, ContinuousMap.add_apply]
        rw [integral_add (integrable_cm f) (integrable_cm g)]
        exact hf.add hg
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, ev, ContinuousMap.zero_apply, mul_zero, Finset.sum_const_zero,
          integral_zero]
        exact tendsto_const_nhds
      smul_mem' := by
        intro c f hf
        simp only [Set.mem_ofPred_eq] at hf ⊢
        simp only [ev_smul, ContinuousMap.smul_apply, smul_eq_mul]
        rw [integral_const_mul]
        exact hf.const_mul c }
  have hspan : Submodule.span ℂ (Set.range (mFourier (d := Fin t))) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    show Tendsto (fun n => ev w p n (mFourier k)) atTop (𝓝 (∫ x, mFourier k x))
    by_cases h0 : k = 0
    · subst h0
      have e1 : ∀ n, ev w p n (mFourier 0) = 1 := by
        intro n
        simp only [ev, mFourier_zero, ContinuousMap.one_apply, mul_one]
        exact_mod_cast hw1 n
      have e2 : ∫ x : UnitAddTorus (Fin t), mFourier (0 : Fin t → ℤ) x = 1 := by
        simp [mFourier_zero]
      rw [show (fun n => ev w p n (mFourier 0)) = fun _ => (1 : ℂ) from funext e1, e2]
      exact tendsto_const_nhds
    · rw [integral_mFourier k h0]
      exact hk k h0
  have hcl : IsClosed (S : Set C(UnitAddTorus (Fin t), ℂ)) := by
    refine isClosed_of_closure_subset fun f hf => ?_
    show Tendsto (fun n => ev w p n f) atTop (𝓝 (∫ x, f x))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨g, hgS, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 3) (by positivity)
    have hg : Tendsto (fun n => ev w p n g) atTop (𝓝 (∫ x, g x)) := hgS
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg (ε / 3) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have a1 : ‖ev w p n f - ev w p n g‖ ≤ dist f g := by
      rw [← ev_sub, dist_eq_norm]; exact ev_norm_le hw0 hw1 n _
    have a2 : ‖(∫ x, g x) - ∫ x, f x‖ ≤ dist f g := by
      rw [← integral_sub (integrable_cm g) (integrable_cm f), dist_comm, dist_eq_norm]
      exact norm_integral_cm_le (g - f)
    have a3 := hN n hn
    rw [dist_eq_norm] at a3 ⊢
    calc ‖ev w p n f - ∫ x, f x‖
        = ‖(ev w p n f - ev w p n g) + (ev w p n g - ∫ x, g x) + ((∫ x, g x) - ∫ x, f x)‖ := by
          congr 1; ring
      _ ≤ ‖ev w p n f - ev w p n g‖ + ‖ev w p n g - ∫ x, g x‖ + ‖(∫ x, g x) - ∫ x, f x‖ :=
          norm_add₃_le
      _ < ε := by linarith
  have hle : (Submodule.span ℂ (Set.range (mFourier (d := Fin t)))).topologicalClosure ≤ S :=
    Submodule.topologicalClosure_minimal _ hspan hcl
  rw [span_mFourier_closure_eq_top] at hle
  exact hle Submodule.mem_top

end WeylCriterionTorus
end G
end PadicSections
