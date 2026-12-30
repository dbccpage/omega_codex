import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.EulerProduct
import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.Bump

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Jacquet
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsRapid IsBruhat hat power norm_power continuous_power)
open SteinbergForms.Analysis.Standard (euler hasProd_euler differentiableAt_euler)
open scoped Classical SchwartzMap Pointwise ComplexConjugate
variable {E : Type} [Field E] [NumberField E]
variable {n : ℕ} {S T : Finset (Place E)} {α : Place E → Fin n → ℂ} {F : Mat n n E → ℂ} {f : GA n E → ℂ} {L : ℂ → ℂ} {g : GA n E} {δ : ℝ}

structure IsNarrow (S : Finset (Place E)) (F : Mat n n E → ℂ) : Prop where
  continuous : Continuous F
  compact : ∃ C, IsCompact C ∧ ∀ x ∈ unitsOff n S, F x.1 ≠ 0 → x ∈ C

variable (n S) in
theorem eventually_isNarrow : ∀ᶠ δ in 𝓝 0, ∀ F : Mat n n E → ℂ, Continuous F → (∀ X, F X ≠ 0 → Close S δ X 1) → IsNarrow S F := by
  obtain ⟨C, c, m⟩ := exists_compact_mem_nhds (1 : GA n E)
  refine (eventually_narrow (S := S) (P := (· ∈ C * Spectrum.principal n 1 E)) (mem_of_superset m (Set.subset_mul_left _ (one_mem _))) ?_).mono
    fun δ h F k near => ⟨k, _, c.mul Spectrum.isCompact_principal, fun x o z => h x o (near _ z)⟩
  rintro v - _ k o ⟨x, p, y, q, rfl⟩
  exact ⟨x, p, _, mul_mem q (Spectrum.matrixAt_mem_of_norm (by simp) o), (mul_assoc ..).symm⟩

theorem IsNarrow.continuous_mul (h : IsNarrow S F) (c : Continuous f) (z) : Continuous fun x => power z x * F x.1 * f x :=
  ((continuous_power z).mul (h.1.comp Units.continuous_val)).mul c

theorem IsNarrow.integrable (h : IsNarrow S F) (c : Continuous f) (z) : IntegrableOn (fun x => power z x * F x.1 * f x) (unitsOff n S) .haar := by
  obtain ⟨C, k, s⟩ := h.2
  exact ((h.continuous_mul c z).continuousOn.integrableOn_compact k).of_forall_sdiff_eq_zero isOpen_unitsOff.measurableSet
    fun x m => by simp [not_not.1 (mt (s x m.1) m.2)]

theorem IsNarrow.differentiable (h : IsNarrow S F) (c : Continuous f) : Differentiable ℂ (bad S F f) :=
  differentiable_integral fun _ => dominated_power (.of_forall (h.integrable c))

theorem eventually_bad_ne (c : IsForm S α f) (ne : f g ≠ 0) (z) : ∀ᶠ δ in 𝓝 0, ∀ F : Mat n n E → ℂ, Continuous F → (∀ X, ‖F X‖ = F X) → F 1 = 1 →
    (∀ X, F X ≠ 0 → Close S δ X 1) → IsNarrow S F ∧ bad S F (fun x => f (g * x)) z ≠ 0 := by
  have d := c.1.1.comp' (continuous_const_mul g)
  filter_upwards [eventually_isNarrow n S, eventually_narrow (S := S) (P := fun x => 0 < (power z x * f (g * x) / f g).re)
    (((Complex.continuous_re.comp' (((continuous_power z).fun_mul d).div_const (f g))).tendsto 1).eventually_const_lt (by simp [ne]))
    fun v o x k m => by rw [power_mul, power_matrixAt m, mul_one, ← mul_assoc g, (c.satake v o).1 k m]; exact id] with δ narrow pos F k real one near
  replace narrow := narrow F k near
  have i := (narrow.integrable d z).div_const (f g)
  refine ⟨narrow, fun e => lt_irrefl (0 : ℝ) (lt_of_lt_of_eq ?_ ((integral_re i).trans (by rw [integral_div, ← bad, e]; simp)))⟩
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem isOpen_unitsOff.measurableSet fun x m => ?_) i.re]
  · exact ((Complex.continuous_re.comp' ((narrow.continuous_mul d z).div_const _)).isOpen_support.inter isOpen_unitsOff).measure_pos _ ⟨1, by simp [one, ne]⟩
  by_cases e : F x.1 = 0
  · simp [e]
  · change 0 ≤ Complex.re _
    rw [mul_comm _ (F _), mul_assoc, mul_div_assoc, ← real, Complex.re_ofReal_mul]
    exact mul_nonneg (norm_nonneg _) (pos x m (near _ e)).le

theorem exists_bad_ne (c : IsForm S α f) (ne : f g ≠ 0) (z) :
    ∃ F, (∃ φ : 𝓢(RealMat n n E, ℂ), IsProduct φ F) ∧ IsUsual S F ∧ IsNarrow S F ∧ bad S F (fun x => f (g * x)) z ≠ 0 := by
  obtain ⟨δ, p, h⟩ := (eventually_bad_ne c ne z).exists_gt
  obtain ⟨F, ⟨φ, b⟩, u, real, one, near⟩ := exists_test_bump (whole_one (n := n) (S := S)) p
  exact ⟨F, ⟨φ, b⟩, u, h _ b.1.rapid.continuous real one near⟩

structure IsPartialLFunction₂ (S : Finset (Place E)) (α : Place E → Fin n → ℂ) (L : ℂ → ℂ) : Prop where
  tempered : ∀ v ∉ S, ∀ i, ‖α v i‖ = 1
  entire : Differentiable ℂ L
  eq (z : ℂ) : (n + 1) / 2 < z.re → L z = euler S α (z - (n - 1) / 2)

theorem one_lt_shift {z : ℂ} : 1 < (z - (n - 1) / 2).re ↔ (n + 1) / 2 < z.re := by simp; constructor <;> intro <;> linarith

theorem isOpen_right (σ : ℝ) : IsOpen {z : ℂ | σ < z.re} := isOpen_lt continuous_const Complex.continuous_re

theorem eqOn_of_large {u v : ℂ → ℂ} {σ τ : ℝ} (p : ∀ z : ℂ, σ < z.re → DifferentiableAt ℂ u z) (q : ∀ z : ℂ, σ < z.re → DifferentiableAt ℂ v z)
    (h : ∀ z : ℂ, τ < z.re → u z = v z) : Set.EqOn u v {z | σ < z.re} :=
  (DifferentiableOn.analyticOnNhd (fun z m => (p z m).differentiableWithinAt) (isOpen_right σ)).eqOn_of_preconnected_of_eventuallyEq
    (DifferentiableOn.analyticOnNhd (fun z m => (q z m).differentiableWithinAt) (isOpen_right σ)) (convex_halfSpace_re_gt σ).isPreconnected
    (z₀ := (max σ τ + 1 : ℝ)) ((le_max_left σ τ).trans_lt (lt_add_one _)) (eventually_of_mem ((isOpen_right τ).mem_nhds ((le_max_right σ τ).trans_lt (lt_add_one _))) h)

theorem exists_isPartialLFunction (two : 2 ≤ n) (c : IsForm S α f) (ne : f ≠ 0) (t : ∀ v ∉ S, ∀ i, ‖α v i‖ = 1) : ∃ L, IsPartialLFunction₂ S α L := by
  have : NeZero n := .of_gt two
  obtain ⟨g, ne⟩ := Function.ne_iff.1 ne
  have (z : ℂ) : ∃ Z J : ℂ → ℂ, Differentiable ℂ Z ∧ Differentiable ℂ J ∧ J z ≠ 0 ∧ ∀ w : ℂ, n < w.re → Z w = euler S α (w - (n - 1) / 2) * J w := by
    obtain ⟨F, ⟨_, b, -⟩, u, narrow, ne⟩ := exists_bad_ne c ne z
    exact ⟨_, _, differentiable_op b c.1 g, narrow.differentiable (c.1.1.comp' (continuous_const_mul g)), ne,
      fun w l => (op_eq two b c.1 l g).trans (integral_euler c b.rapid u l t g)⟩
  choose Z J a b ne e using this
  have d (z : ℂ) (l : (n + 1) / 2 < z.re) : DifferentiableAt ℂ (fun w => euler S α (w - (n - 1) / 2)) z :=
    (differentiableAt_euler t (one_lt_shift.2 l)).fun_comp' z (differentiableAt_id.sub_const _)
  refine ⟨fun z => if (n + 1) / 2 < z.re then euler S α (z - (n - 1) / 2) else Z z z / J z z, t, fun z => ?_, fun _ l => ite_eq_left l⟩
  refine ((a z z).fun_div (b z z) (ne z)).congr_of_eventuallyEq (((b z z).continuousAt.eventually_ne (ne z)).mono fun s j => ?_)
  dsimp only; split_ifs with k
  · exact (eq_div_iff j).2 (eqOn_of_large (fun w _ => a z w) (fun w l => (d w l).fun_mul (b z w)) (e z) k).symm
  · exact (div_eq_div_iff (ne s) j).2 (congrFun (eq_of_large ((a s).fun_mul (b z)) ((a z).fun_mul (b s)) (σ := n) fun u p => by rw [e s u p, e z u p]; ring) s)

namespace IsPartialLFunction₂
variable (h : IsPartialLFunction₂ S α L)
include h

theorem ne_zero {z : ℂ} (l : (n + 1) / 2 < z.re) : L z ≠ 0 := h.eq z l ▸ Complex.exp_ne_zero _

theorem order_ne_top (z) : analyticOrderAt L z ≠ ⊤ := fun e => h.ne_zero (z := (n + 1) / 2 + 1) (by simp) <|
  congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z h.entire.analyticAt).1 e) _

theorem inv : IsPartialLFunction₂ S α⁻¹ fun z => conj (L (conj z)) := by
  refine ⟨by simpa using h.tempered, fun z => differentiableAt_conj_conj_iff.2 (h.entire _), fun z l => ?_⟩
  rw [h.eq (conj z) l, ← SteinbergForms.Analysis.Standard.euler_inv h.tempered]
  simp [map_ofNat]

theorem mono (s : S ⊆ T) : IsPartialLFunction₂ T α fun z => L z * ∏ v ∈ T \ S, factor v (α v) z := by
  have t (v) (o : v ∉ T) := h.tempered v (mt (s ·) o)
  refine ⟨t, h.entire.mul (.fun_finsetProd fun _ _ => differentiable_factor _ _), fun z l => ?_⟩
  have e {S : Finset (Place E)} (t : ∀ v ∉ S, ∀ i, ‖α v i‖ = 1) := (hasProd_subtype_iff_mulIndicator (s := {v | v ∉ S}) (f := fun v => (factor v (α v) z)⁻¹)).1
    ((hasProd_euler t (one_lt_shift.2 l)).congr_fun fun _ => (Finset.prod_inv_distrib ..).symm)
  rw [h.eq z l]
  refine ((e h.tempered).mul (hasProd_subtype_iff_mulIndicator.1 ((T \ S).hasProd _))).unique ((e t).congr_fun fun v => ?_)
  by_cases o : v ∈ S
  · simp [o, s o]
  · by_cases m : v ∈ T <;> simp [o, m, factor_ne_zero (h.tempered v o) (z := z) (by linarith)]

theorem op_eq (two : 2 ≤ n) (c : IsForm S α f) (b : IsBruhat F) (u : IsUsual S F) {z : ℂ} (l : n < z.re) (g) :
    op F z f g = L z * bad S F (fun x => f (g * x)) z := by
  have : NeZero n := .of_gt two
  have : (2 : ℝ) ≤ n := mod_cast two
  rw [h.eq z (by linarith), Jacquet.op_eq two b c.1 l, integral_euler c b.rapid u l h.tempered]

theorem op_narrow (two : 2 ≤ n) (c : IsForm S α f) (b : IsBruhat F) (u : IsUsual S F) (k : IsNarrow S F) (z g) :
    op F z f g = L z * bad S F (fun x => f (g * x)) z :=
  have : NeZero n := .of_gt two
  congrFun (eq_of_large (differentiable_op b c.1 g) (h.entire.fun_mul (k.differentiable (c.1.1.comp' (continuous_const_mul g)))) fun _ l => h.op_eq two c b u l g) z

theorem hasEuler (two : 2 ≤ n) (c : IsForm S α f) : HasEuler f := (eventually_ge_atTop S).mono fun _ s =>
  ⟨_, n, (h.mono s).entire, fun _ => (h.mono s).ne_zero, fun _ b u _ => (h.mono s).op_eq two (c.mono s) b u⟩

end IsPartialLFunction₂

end Grand.Jacquet
