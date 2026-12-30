import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.Entire
import Gln.GaussianModel.AllRanks.CuspForms.Whittaker

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Jacquet
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsRapid IsBruhat hat power norm_power continuous_power)
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E]
variable {n o : ℕ} {S : Finset (Place E)} {α : Place E → Fin n → ℂ} {F : Mat n n E → ℂ} {f : GA n E → ℂ} {L : ℂ → ℂ} {s : ℂ}

theorem whittaker_integral (c : IsCusp f) {k : GA n E → ℂ} (i : Integrable k .haar) (g) :
    whittaker 1 (fun g => ∫ x, k x * f (g * x) ∂.haar) g = ∫ x, k x * whittaker 1 f (g * x) ∂.haar := by
  simp only [whittaker, ← integral_mul_const, ← integral_const_mul, ← mul_assoc]
  exact integral_integral_swap ((c.integrable (i.comp_snd _) (((continuous_upper.mul_const g).measurable.comp measurable_fst).mul measurable_snd)).mul_bdd
    ((continuous_additiveCharacter₆.comp continuous_simple.neg).measurable.comp measurable_fst).aestronglyMeasurable (.of_forall fun _ => (norm_additiveCharacter₄ _).le))

theorem bounded_whittaker (c : IsCusp f) : ∃ C, ∀ g, ‖whittaker 1 f g‖ ≤ C := c.bounded.imp fun C b g =>
  (norm_integral_le_of_norm_le_const (C := C) (.of_forall fun _ => by simpa using b _)).trans (by simp)

theorem exists_derivative [NeZero n] (b : IsBruhat F) (j s) : ∃ k : GA n E → ℂ, Integrable k .haar ∧
    ∀ f, Continuous f → (∃ C, ∀ g, ‖f g‖ ≤ C) → iteratedDeriv j (zeta F f) s = ∫ x, k x * f x ∂.haar := by
  refine ⟨_, (dominated_iteratedDeriv (dominated_zeta (f := 1) b continuous_const ⟨1, by simp⟩ s) j).integrable, fun f c l =>
    (congrFun (iteratedDeriv_integral (dominated_zeta b c l) j) s).trans (congrArg _ (funext fun x => ?_))⟩
  simp only [iteratedDeriv_mul_const_field, Pi.one_apply, mul_one]

theorem IsPartialLFunction₂.vanishes (h : IsPartialLFunction₂ S α L) (two : 2 ≤ n) (c : IsForm S α f) (l : n / 2 < s.re) (z : (o + 1 : ℕ) ≤ analyticOrderAt L s) : Vanishes f s o := by
  have : NeZero n := .of_gt two
  intro F b
  obtain ⟨T, u, sub⟩ := ((eventually_usual b).and (eventually_ge_atTop S)).exists
  suffices ∀ j < o + 1, (fun g => iteratedDeriv j (zeta F fun x => f (g * x)) s) = 0 from
    fun g => (le_order_iff (differentiable_op b c.1 g)).2 fun j lt => congrFun (this j lt) g
  intro j lt
  obtain ⟨k, i, e⟩ := exists_derivative b j s
  rw [funext fun g => e _ (c.1.1.comp' (continuous_const_mul g)) (c.bounded.imp fun _ h _ => h _)]
  refine (c.1.integral i measurable_id').eq_zero_of_whittaker fun g => ?_
  have cont := (continuous_whittaker (a := 1) c.1.1).comp' (continuous_const_mul g)
  have bdd : ∃ C, ∀ x, ‖whittaker 1 f (g * x)‖ ≤ C := (bounded_whittaker c.1).imp fun _ h _ => h _
  have entire := differentiable_zeta b cont bdd
  rw [whittaker_integral c.1 i, ← e _ cont bdd]
  have d (w : ℂ) (l : n / 2 < w.re) : DifferentiableAt ℂ (bad T F fun x => whittaker 1 f (g * x)) w := by
    refine (dominated_power (eventually_of_mem ((isOpen_right _).mem_nhds l) fun w (l : n / 2 < w.re) => ?_)).hasDerivAt.differentiableAt
    refine (c.1.integrable_whittaker b.rapid T (s := w - (n - 1) / 2) (by simp; linarith) g).congr (.of_forall fun x => ?_)
    simp only [sub_add_cancel, ← power_eq]
    exact (mul_rotate ..).symm
  have same := eqOn_of_large (τ := n) (fun w _ => entire w) (fun w l => ((h.mono sub).entire w).fun_mul (d w l)) fun w l => by
    have (f : GA n E → ℂ) : bad T F f w = ∫ x, (unitsOff n T : Set (GA n E)).indicator (fun x => power w x * F x.1) x * f x ∂.haar := by
      simp only [bad, ← integral_indicator isOpen_unitsOff.measurableSet, Set.indicator_mul_left]
    rw [zeta, ← whittaker_integral c.1 (integrable_kernel b w), this,
      ← whittaker_integral c.1 ((integrable_power b.rapid l).indicator isOpen_unitsOff.measurableSet), whittaker, whittaker, ← integral_const_mul]
    refine congrArg _ (funext fun y => ?_)
    rw [← this, ← mul_assoc, ← (h.mono sub).op_eq two (c.mono sub) b u l]; rfl
  have a := DifferentiableOn.analyticAt (fun w l => (d w l).differentiableWithinAt) ((isOpen_right _).mem_nhds l)
  refine (le_order_iff entire).1 ?_ j lt
  rw [analyticOrderAt_congr (same.eventuallyEq_of_mem ((isOpen_right _).mem_nhds l))]
  simp only [mul_rotate (L _)]
  exact z.trans (le_order_mul (.mul ((Differentiable.fun_finsetProd fun _ _ => differentiable_factor _ _).analyticAt s) a) (h.entire.analyticAt s))

theorem Vanishes.reflect (h : Vanishes f s o) (two : 2 ≤ n) (c : IsCusp f) : Vanishes (fun g => f (dual g)) (n - s) o := fun F b g => by
  have : NeZero n := .of_gt two
  refine (le_order_iff (differentiable_op b c.dual g)).2 fun j l => ?_
  simp only [op_dual two b c.dual, dual_dual]
  rw [iteratedDeriv_comp_const_sub j (op (tilde F) · f (dual g))]
  simp [(le_order_iff (differentiable_op (bruhat_tilde b) c _)).1 (h _ (bruhat_tilde b) _) j l]

theorem Vanishes.isZero (h : Vanishes f s o) (two : 2 ≤ n) (c : IsCusp f) (b : IsBruhat F) : Edge.IsZero f F s :=
  have : NeZero n := .of_gt two
  ⟨_, differentiable_op b c 1, (le_order_iff (differentiable_op b c 1)).1 (h F b 1) 0 o.succ_pos, n,
    fun z l => by simp only [op_eq two b c l, one_mul, mul_right_comm]⟩

theorem IsPartialLFunction₂.isZero (h : IsPartialLFunction₂ S α L) (two : 2 ≤ n) (c : IsForm S α f) (l : n / 2 < s.re) (z : L s = 0) (b : IsBruhat F) :
    Edge.IsZero f F s ∧ Edge.IsZero f F (n - conj s) :=
  ⟨(h.vanishes (o := 0) two c l ((le_order_iff h.entire).2 (by simpa))).isZero two c.1 b,
    ((h.inv.vanishes (o := 0) (s := conj s) two c.dual l ((le_order_iff h.inv.entire).2 (by simpa))).reflect two c.1.dual).isZero two c.1 b⟩

end Grand.Jacquet
