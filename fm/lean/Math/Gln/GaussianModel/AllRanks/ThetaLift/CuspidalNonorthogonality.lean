import Gln.GaussianModel.AllRanks.ThetaLift.CuspDepth

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Edge
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open MeasureTheory hiding integral
open RamanujanBound.Cusp.Bounded (Grows spread)
open Module (finrank)
open scoped ENNReal ComplexConjugate Pointwise
open Real (exp)
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {C : Set (GA n E)} {φ ψ : GA n E → ℂ} {s B T : ℝ}

theorem grows_mono (G : Grows s φ) (l : s ≤ B) (b : ∀ g, ‖ψ g‖ ≤ ‖φ g‖) : Grows B ψ := fun C c =>
  have ⟨A, h⟩ := G C c
  ⟨|A|, fun t a x m => by have := Bounded.spread_nonneg (t := t); grw [b, h t a x m, ← l, ← le_abs_self A]⟩

theorem grows_translate (G : Grows s φ) (h) : Grows s fun g => φ (g * h) := fun C c =>
  (G _ (c.image (continuous_mul_const h))).imp fun A b t a x m => by simpa only [mul_assoc] using b t a _ ⟨x, m, rfl⟩

theorem IsCusp.translate (c : IsCusp φ) (h) : IsCusp fun g => φ (g * h) :=
  ⟨c.1.comp (measurable_mul_const h), by simp [mul_assoc, c.left], fun k a b g => by simpa only [mul_assoc] using c.zero k a b (g * h)⟩

theorem abs_size_le {g : GA n E} (h : g ∈ boundedDeterminantSet₂ n E T) : |size g| ≤ T / |(finrank ℚ E * n : ℝ)| := by rw [size, abs_div, abs_neg]; gcongr; exact h

structure IsSlabCuspFunction (B : ℝ) (φ : GA n E → ℂ) : Prop extends IsCusp φ where
  grows : Grows (-B) φ
  supportSubsetSlab : ∃ T, ∀ g, φ g ≠ 0 → g ∈ boundedDeterminantSet₂ n E T

def cutoffNear (a p : ℝ) : ℝ := max (1 - |p - a|) 0

@[fun_prop] theorem continuous_cutoffNear (a) : Continuous (cutoffNear a) := by unfold cutoffNear; fun_prop

theorem norm_tent_mul_le (a p) (z : ℂ) : ‖cutoffNear a p * z‖ ≤ ‖z‖ := by
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Complex.norm_real, Real.norm_eq_abs, cutoffNear]; grind)

theorem abs_le_of_cutoffNear_mul_ne_zero {a p} {z : ℂ} (h : cutoffNear a p * z ≠ 0) : |p| ≤ |a| + 1 := by
  have := Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul h); rw [cutoffNear] at this; grind

theorem IsCusp.isSlabCuspFunction_cutoffNear_mul (c : IsCusp φ) (G : Grows (-B) φ) (a) : IsSlabCuspFunction B fun g => cutoffNear a (detPos g) * φ g :=
  ⟨c.weight (η := fun p => cutoffNear a p) (by fun_prop), grows_mono G le_rfl fun _ => norm_tent_mul_le .., _, fun _ => abs_le_of_cutoffNear_mul_ne_zero⟩

namespace IsSlabCuspFunction
variable (p : IsSlabCuspFunction B φ)
include p

theorem translate (h) : IsSlabCuspFunction B fun g => φ (g * h) where
  toIsCusp := p.1.translate h
  grows := grows_translate p.grows h
  supportSubsetSlab := have ⟨T, s⟩ := p.supportSubsetSlab; ⟨T + |detPos h|, fun g z => by have := s _ z; simp only [mem_boundedDeterminantSet_iff, detPos_mul] at this ⊢; grind⟩

theorem below (l : -B ≤ s) (A) : Below s A φ := by
  obtain ⟨K, b⟩ := below_of_grows (grows_mono p.grows l fun _ => le_rfl) p.left
  obtain ⟨T, h⟩ := p.supportSubsetSlab
  refine ⟨K + |A| * (T / |(finrank ℚ E * n : ℝ)|), fun g => ?_⟩
  by_cases z : φ g = 0
  · simp [z, Real.exp_nonneg]
  · grw [b, ← abs_size_le (h g z), ← abs_mul, ← neg_le_abs]; gcongr 1; linarith

theorem dominated (l : s ≤ B) (A K : ℝ) : ∃ b, Integrable b (vol n E) ∧ ∀ g, ‖φ g‖ * exp (K + s * depth g + A * |size g|) ≤ b g := by
  obtain ⟨L, b⟩ := p.below (neg_le_neg l) 0
  obtain ⟨T, h⟩ := p.supportSubsetSlab
  refine ⟨(RamanujanBound.Change.boundedDeterminantSet₂ n E T).indicator fun _ => exp (L + K + |A| * (T / |(finrank ℚ E * n : ℝ)|)),
    (integrableOn_const (vol_slab_lt_top T).ne).integrable_indicator isClosed_boundedDeterminantSet₂.measurableSet, fun g => ?_⟩
  by_cases z : φ g = 0
  · rw [z, norm_zero, zero_mul]; exact Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) g
  · grw [Set.indicator_of_mem (h g z), b, ← Real.exp_add, ← abs_size_le (h g z), ← le_abs_self A]; gcongr 1; linarith

theorem dominated_mul (G : Grows B ψ) (left : ∀ γ g, ψ (global γ * g) = ψ g) (c : IsCompact C) :
    ∃ b, Integrable b (vol n E) ∧ ∀ g, ∀ h ∈ C, ‖φ g * ψ (g * h)‖ ≤ b g := by
  obtain ⟨K, a⟩ := bound_of_grows G left c
  obtain ⟨b, i, l⟩ := p.dominated le_rfl 0 K
  exact ⟨b, i, fun g h m => by grw [norm_mul, a g h m]; simpa using l g⟩

end IsSlabCuspFunction

theorem eq_zero_of_small (pos : 0 ≤ B) (c : Continuous ψ) (z : IsCusp ψ) (G : Grows (-B) ψ) (o : ∀ φ, IsSlabCuspFunction B φ → ∫ g, φ g * ψ g ∂vol n E = 0) (x) : ψ x = 0 := by
  have p := IsCusp.isSlabCuspFunction_cutoffNear_mul (φ := fun g => conj (ψ g)) ⟨c.star.measurable, by simp [z.left], fun k a b g => by rw [integral_conj, z.zero k a b, map_zero]⟩
    (grows_mono G le_rfl (by simp)) (detPos x)
  let w (g : GA n E) := cutoffNear (detPos x) (detPos g) * ‖ψ g‖ ^ 2
  have e (g) : cutoffNear (detPos x) (detPos g) * conj (ψ g) * ψ g = w g := by simp [w, mul_assoc, Complex.conj_mul']
  have cont : Continuous w := by fun_prop
  obtain ⟨b, i, l⟩ := p.dominated_mul (grows_mono G (neg_le_self pos) fun _ => le_rfl) z.left (isCompact_singleton (x := 1))
  have null := o _ p
  simp only [e, integral_complex_ofReal, Complex.ofReal_eq_zero] at null
  rw [integral_eq_zero_iff_of_nonneg (f := w) (fun g => mul_nonneg (le_max_right ..) (sq_nonneg _))
    (i.mono' cont.aestronglyMeasurable (.of_forall fun g => by simpa only [mul_one, e, Complex.norm_real] using l g 1 rfl))] at null
  have : ∫⁻ g, ‖w g‖ₑ ∂.haar = 0 := by
    rw [← tsum_lintegral_vol]
    exact ENNReal.tsum_eq_zero.2 fun γ => lintegral_eq_zero_of_ae_eq_zero (null.mono fun g h => by simpa [w, z.left] using h)
  simpa [w, cutoffNear] using congrFun ((cont.enorm.ae_eq_iff_eq .haar continuous_zero).1 ((lintegral_eq_zero_iff cont.enorm.measurable).1 this)) x

theorem eq_zero_of_grows (l : 2 ≤ n) (pos : 0 ≤ B) (k : ℕ) (a : s ≤ B) (b : s + B ≤ k * (n : ℝ)⁻¹) (c : Continuous ψ) (z : IsCusp ψ) (G : Grows s ψ)
    (o : ∀ φ, IsSlabCuspFunction B φ → ∫ g, φ g * ψ g ∂vol n E = 0) (x) : ψ x = 0 := by
  induction k generalizing s ψ with
  | zero => exact eq_zero_of_small pos c z (grows_mono G (by push_cast at b; linarith) fun _ => le_rfl) o x
  | succ k ih =>
    refine norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_)
    obtain ⟨V, m, near⟩ := Bounded.exists_conv_near c x p
    obtain ⟨κ, bump, lip⟩ := Bounded.exists_lip m
    have ker := bump.toIsKernel
    have cont := ker.continuous_conv c.locallyIntegrable
    suffices Bounded.conv κ ψ x = 0 by simpa [this] using near κ bump
    refine ih ((sub_le_self _ (by positivity)).trans a) (by push_cast at b; linarith) cont
      ⟨cont.measurable, by simp [Bounded.conv, mul_assoc, z.left], fun j p q => ker.constant_term c.locallyIntegrable (.of_forall (z.zero j p q))⟩
      (G.conv l c z.left ((isCuspidal_iff c z.left).2 z.zero) ker lip) fun φ p => ?_
    obtain ⟨u, i, le⟩ := p.dominated_mul (grows_mono G a fun _ => le_rfl) z.left ker.compact
    have e (h) : ∫ g, φ g * ψ (g * h) ∂vol n E = 0 := by
      simpa using (integral_vol_mul (by simp [mul_assoc, p.left, z.left]) h).trans (o _ (p.translate h⁻¹))
    simp only [Bounded.conv, ← integral_const_mul, mul_smul_comm]
    rw [integral_integral_swap]
    · simp only [integral_smul, e, smul_zero, integral_zero]
    refine (i.mul_prod (ker.continuous.integrable_of_hasCompactSupport ker.compact).norm).mono' (Measurable.aestronglyMeasurable <|
      (ker.continuous.measurable.comp measurable_snd).smul ((p.measurable.comp measurable_fst).mul (z.1.comp measurable_mul))) (.of_forall fun ⟨g, h⟩ => ?_)
    rw [Function.uncurry_apply_pair, norm_smul, mul_comm]
    by_cases ne : κ h = 0
    · simp [ne]
    · grw [le g h (subset_tsupport _ ne)]

theorem eq_zero_of_moderate (l : 2 ≤ n) (c : Continuous ψ) (z : IsCusp ψ) {K} (pos : 0 ≤ s) (b : ∀ g, ‖ψ g‖ ≤ exp (K + s * (depth g + |size g|)))
    (o : ∀ᶠ B in atTop, ∀ φ, IsSlabCuspFunction B φ → ∫ g, φ g * ψ g ∂vol n E = 0) (x) : ψ x = 0 := by
  obtain ⟨B, o, big⟩ := (o.and (eventually_ge_atTop s)).exists
  obtain ⟨k, h⟩ := exists_nat_ge ((s + B) * n)
  suffices cutoffNear (detPos x) (detPos x) * ψ x = 0 by simpa [cutoffNear] using this
  refine eq_zero_of_grows (ψ := fun g => cutoffNear (detPos x) (detPos g) * ψ g) l (pos.trans big) k big ((le_mul_inv_iff₀ (by positivity)).2 h) (by fun_prop)
    (z.weight (η := fun p => cutoffNear _ p) (by fun_prop)) (fun C c => ?_) (fun φ p => ?_) x
  · obtain ⟨D, d⟩ := depth_le c
    refine ⟨exp (K + s * (D + (|detPos x| + 1) / |(finrank ℚ E * n : ℝ)|)), fun t _ y m => ?_⟩
    by_cases z : cutoffNear (detPos x) (detPos (torus E t * y)) * ψ (torus E t * y) = 0
    · dsimp only; rw [z, norm_zero]; positivity
    · dsimp only; grw [norm_tent_mul_le, b, d t y m, abs_size_le (abs_le_of_cutoffNear_mul_ne_zero z), ← Real.exp_add]; gcongr 1; linarith
  · exact (integral_congr_ae (.of_forall fun g => by ring)).trans (o _ (p.1.isSlabCuspFunction_cutoffNear_mul p.grows (detPos x)))

end Grand.Edge
