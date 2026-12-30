import Gln.GaussianModel.AllRanks.ThetaLift.SingularTerms
import Gln.GaussianModel.AllRanks.ThetaLift.CuspidalNonorthogonality
import Mathlib.Analysis.Calculus.ParametricIntegral

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Edge
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open MeasureTheory hiding integral
open RamanujanBound.Cusp.Bounded (Grows spread)
open Module (finrank)
open scoped ENNReal
open Real (exp)
variable {m n : ℕ} {E : Type} [Field E] [NumberField E] {f F : GA n E → ℂ} {Φ : Mat m n E → ℂ}

theorem differentiable_of_pairs {Z : ℂ → ℂ} (p : ∀ z, Pairs (fun h => power z h * f h) F (Z z)) : Differentiable ℂ Z := fun s => by
  rw [← funext fun z => (p z).eq]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun z h => -detPos h * (power z h * f h * F h)) (Metric.ball_mem_nhds s one_pos)
    (.of_forall fun z => (p z).1.1) (p s).1 ((Continuous.aestronglyMeasurable (by fun_prop)).mul (p s).1.1) (.of_forall fun h z m => ?_)
    ((p (s + 2)).1.norm.sup (p (s - 2)).1.norm) (.of_forall fun h z _ => ?_)).2.differentiableAt
  · have := abs_le.1 ((Complex.abs_re_le_norm _).trans (mem_ball_iff_norm.1 m).le)
    have le : |detPos h| ≤ exp |detPos h| := by linarith [Real.add_one_le_exp |detPos h|]
    simp only [Pi.sup_apply, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_power, ← mul_assoc, Complex.add_re, Complex.sub_re, Complex.re_ofNat] at this ⊢
    grw [le, ← Real.exp_add]
    obtain ⟨e, l⟩ | ⟨e, l⟩ := abs_cases (detPos h)
    · apply le_sup_of_le_right; gcongr 3; nlinarith
    · apply le_sup_of_le_left; gcongr 3; nlinarith
  · exact ((((hasDerivAt_neg' z).mul_const (detPos h : ℂ)).cexp.mul_const (f h)).mul_const (F h)).congr_deriv (by rw [power]; ring)

def lift (f : GA n E → ℂ) (Φ : Mat m n E → ℂ) (s : ℂ) (g : GA m E) : ℂ := ∫ h, power s h * f h * theta Φ g h ∂vol n E

structure IsSmall (f : GA n E → ℂ) : Prop extends IsCusp f where
  grows (s : ℝ) : Grows s f

namespace IsSmall
variable (c : IsSmall f) (b : IsBalanced Φ) (s : ℂ)
include c

theorem below (B) : Below B (finrank ℚ E * n * s.re) fun h => power s h * f h := by simpa using (below_of_grows (c.grows B) c.left).power s

include b

theorem integrand_le : ∃ B ≥ 0, ∃ K, ∀ g h, ‖power s h * f h * theta Φ g h‖ ≤ exp (B * (depth g + |size g|)) * exp (K - |size h|) := by
  have u := c.below s
  generalize finrank ℚ E * n * s.re = a at u
  obtain ⟨B, pos, K, v⟩ := b.theta_le (|a| + 1)
  obtain ⟨L, u⟩ := u (-B)
  refine ⟨B + (|a| + 1), by positivity, K + L, fun g h => ?_⟩
  rw [← Real.exp_add]
  refine norm_mul_le_exp (u h) (v g h) ?_
  grw [abs_sub_comm, ← abs_sub_abs_le_abs_sub, le_abs_self (a * size h), abs_mul]
  linarith [mul_nonneg pos (abs_nonneg (size g)), mul_nonneg (abs_nonneg a) (depth_nonneg g), depth_nonneg g]

theorem measurable_integrand : Measurable fun p : GA m E × GA n E => power s p.2 * f p.2 * theta Φ p.1 p.2 :=
  ((c.1.power s).1.comp measurable_snd).mul b.1.rapid.continuous_theta.measurable

variable [NeZero n]

theorem continuous_lift : Continuous (lift f Φ s) := continuous_iff_continuousAt.2 fun g => by
  obtain ⟨B, pos, K, l⟩ := c.integrand_le b s
  obtain ⟨C, cpt, near⟩ := exists_compact_mem_nhds g
  obtain ⟨M, d⟩ := exists_compact_le cpt
  exact continuousAt_of_dominated (.of_forall fun g => ((c.measurable_integrand b s).comp (measurable_prodMk_left (x := g))).aestronglyMeasurable)
    (eventually_of_mem near fun g m => .of_forall fun h => by grw [l, d g m]) ((integrable_size n E K).const_mul (exp (B * M)))
    (.of_forall fun h => ((b.1.rapid.continuous_theta.comp' (Continuous.prodMk_left h)).const_mul _).continuousAt)

theorem dominated_box (k : ℕ) {D : Set (GA m E)} (d : IsCompact D) :
    ∃ u, Integrable u (vol n E) ∧ ∀ᵐ x ∂box m E, ∀ g ∈ D, ∀ h, ‖power s h * f h * theta Φ (unipotent k x * g) h‖ ≤ u h := by
  obtain ⟨B, pos, K, l⟩ := c.integrand_le b s
  obtain ⟨C, cpt, mem⟩ := exists_box m E
  obtain ⟨M, d⟩ := exists_compact_le ((cpt.image (continuous_unipotent (k := k))).mul d)
  exact ⟨_, (integrable_size n E K).const_mul (exp (B * M)), mem.mono fun x p g q h => by grw [l, d _ (Set.mul_mem_mul (Set.mem_image_of_mem _ p) q)]⟩

theorem pairs_lift (k : ℕ) (g) {χ : Box m E → Circle} (cont : Continuous χ) : Pairs (fun h => power s h * f h)
    (fun h => ∫ x, theta Φ (unipotent k x * g) h * χ x ∂box m E) (∫ x, lift f Φ s (unipotent k x * g) * χ x ∂box m E) := by
  obtain ⟨u, i, l⟩ := c.dominated_box b s k (isCompact_singleton (x := g))
  replace i : Integrable (Function.uncurry fun x h => power s h * f h * theta Φ (unipotent k x * g) h * χ x) ((box m E).prod (vol n E)) :=
    (i.comp_snd _).mono' (((c.measurable_integrand b s).comp (((continuous_unipotent (k := k)).mul_const g).measurable.prodMap measurable_id)).mul
      (cont.subtype_val.measurable.comp measurable_fst)).aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_fst.ae l).mono fun p h => by rw [Function.uncurry, norm_mul, Circle.norm_coe, mul_one]; exact h g rfl _)
  constructor <;> simp only [lift, ← integral_const_mul, ← integral_mul_const, ← mul_assoc]
  exacts [i.integral_prod_right, (integral_integral_swap i).symm]

theorem lift_eq_zero (lt : n < m) (z : ∀ k, 0 < k → k < m → ∀ g, ∫ x, lift f Φ s (unipotent k x * g) ∂box m E = 0) (g) : lift f Φ s g = 0 := by
  obtain ⟨B, pos, K, l⟩ := c.integrand_le b s
  have cont := c.continuous_lift b s
  have i := integrable_size n E K
  refine eq_zero_of_moderate (by have := NeZero.ne n; omega) cont ⟨cont.measurable, by simp [lift, theta_left], z⟩ pos (fun g => le_exp_add <|
    (norm_integral_le_of_norm_le (i.const_mul _) (.of_forall (l g))).trans_eq ((integral_const_mul ..).trans (mul_comm ..))) ?_ g
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop (rate m n E + 1)] with A big large φ p
  obtain ⟨u, j, le⟩ := p.dominated big B 0
  simp only [lift, ← integral_const_mul]
  rw [integral_integral_swap]
  · simp only [mul_left_comm (φ _), integral_const_mul, fun h => (p.1.pairs_theta_zero_of_lt_columns lt b.1.rapid b.zero (p.below (neg_le_neg large) _) le_rfl h).eq, mul_zero, integral_zero]
  · refine (j.mul_prod i).mono' ((p.measurable.comp measurable_fst).mul (c.measurable_integrand b s)).aestronglyMeasurable (.of_forall fun q => ?_)
    grw [Function.uncurry, norm_mul, l, ← le, zero_add, mul_add, mul_assoc]

end IsSmall
end Grand.Edge
