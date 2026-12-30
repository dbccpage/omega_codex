import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.AbstractUnfolding
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Embeddings
open MeasureTheory Filter
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.PoincareSeriesBound
open AbstractUnfolding
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {Γ N : Subgroup H} [Countable Γ] {μ : Measure H}
  [μ.IsMulLeftInvariant] [SFinite μ] {ν : Measure N} [ν.IsMulLeftInvariant] [SFinite ν]
  [ν.IsInvInvariant] {E : Set N} {ι : Type} {r : ι → H} {m α : H → ℂ} {χ : N → ℂ}
def bP (ν : Measure N) (E : Set N) (m : H → ℂ) (g : H) : ℝ≥0∞ := ∫⁻ e in E, ‖m (e.1⁻¹ * g)‖ₑ ∂ν
def bC (ν : Measure N) (E : Set N) (χ : N → ℂ) (m : H → ℂ) (g : H) : ℂ :=
  ∫ e in E, m (e.1⁻¹ * g) * χ e ∂ν
def wN (ν : Measure N) (χ : N → ℂ) (m : H → ℂ) (g : H) : ℂ := ∫ x, m (x.1⁻¹ * g) * χ x ∂ν
def UP (Γ : Subgroup H) (ν : Measure N) (E : Set N) (m : H → ℂ) (g : H) : ℝ≥0∞ :=
  ∑' γ : Γ, bP ν E m (γ.1 * g)
theorem enorm_mul_of_norm_eq_one {a b : ℂ} (h : ‖b‖ = 1) : ‖a * b‖ₑ = ‖a‖ₑ := by
  rw [← ofReal_norm, norm_mul, h, mul_one, ofReal_norm]
theorem measurable_poincare_majorant (hm : Measurable m) : Measurable (bP ν E m) :=
  (hm.comp meas_inv_mul).enorm.lintegral_prod_left'
theorem measurable_bC (hm : Measurable m) (hχ : Measurable χ) : Measurable (bC ν E χ m) :=
  ((hm.comp meas_inv_mul).mul (hχ.comp measurable_fst)).stronglyMeasurable.integral_prod_left'.measurable
theorem enorm_bC_le_bP (h1 : ∀ x, ‖χ x‖ = 1) (g) : ‖bC ν E χ m g‖ₑ ≤ bP ν E m g :=
  (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun _ => enorm_mul_of_norm_eq_one (h1 _))
theorem measurable_inv_mul_mul (g : H) : Measurable fun p : N × H => p.1.1⁻¹ * (g * p.2) := by
  have : Continuous fun p : N × H => p.1.1⁻¹ * (g * p.2) := by fun_prop
  exact this.measurable
theorem lintegral_swap_poincare_majorant (hm : Measurable m) (hα : Measurable α) (g) :
    ∫⁻ e in E, ∫⁻ x, ‖α x * m (e.1⁻¹ * (g * x))‖ₑ ∂μ ∂ν = ∫⁻ x, ‖α x‖ₑ * bP ν E m (g * x) ∂μ := by
  rw [lintegral_lintegral_swap (f := fun (e : N) x => ‖α x * m (e.1⁻¹ * (g * x))‖ₑ)
    ((hα.comp measurable_snd).mul (hm.comp (measurable_inv_mul_mul g))).enorm.aemeasurable]
  refine lintegral_congr fun x => ?_
  simp only [enorm_mul]
  exact lintegral_const_mul _ ((hm.comp (meas_inv_mul.comp measurable_prodMk_right)).enorm)
theorem bP_le_lintegral_of_reproducing (hm : Measurable m) (hα : Measurable α) (rep : ∀ g, m g = ∫ x, α x * m (g * x) ∂μ) (g) :
    bP ν E m g ≤ ∫⁻ x, ‖α x‖ₑ * bP ν E m (g * x) ∂μ := by
  rw [← lintegral_swap_poincare_majorant hm hα]
  refine lintegral_mono fun e => ?_
  rw [rep]; simp only [mul_assoc]
  exact enorm_integral_le_lintegral_enorm _
theorem exists_summable_majorant (hE1 : ν E = 1) (hm : Measurable m) (hα : Measurable α)
    (rep : ∀ g, m g = ∫ x, α x * m (g * x) ∂μ) {Ω S : Set H} {c cnt : ℝ≥0∞}
    (hb : ∀ x, ‖α x‖ₑ ≤ Ω.indicator (fun _ => c) x) (hS : MeasurableSet S)
    (hc : ∀ y, ∑' γ : Γ, S.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1⁻¹ * y) ≤ cnt) :
    ∃ Mj : Γ → ℝ≥0∞, ∑' γ, Mj γ ≤ c * (cnt * ∫⁻ g, ‖m g‖ₑ ∂μ) ∧
      ∀ g, (∀ x ∈ Ω, g * x ∈ S) → ∀ γ : Γ, bP ν E m (γ.1 * g) ≤ Mj γ := by
  have hb' := measurable_poincare_majorant (ν := ν) (E := E) hm
  have hi : Measurable (S.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hS
  have hj (γ : Γ) : Measurable fun y => S.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1⁻¹ * y) * bP ν E m y :=
    (hi.comp (measurable_const_mul γ.1⁻¹)).mul hb'
  refine ⟨fun γ => c * ∫⁻ y, S.indicator (fun _ => 1) (γ.1⁻¹ * y) * bP ν E m y ∂μ, ?_, fun g hg γ => ?_⟩
  · rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun γ : Γ => (hj γ).aemeasurable,
      ← lint_E (μ := μ) hE1 hm.enorm]
    refine le_trans ?_ (mul_le_mul_right (lintegral_const_mul cnt hb').le c)
    gcongr with y
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_left (hc y) _
  · refine (bP_le_lintegral_of_reproducing hm hα rep _).trans ?_
    beta_reduce
    rw [← lintegral_const_mul _ (hj γ), ← lintegral_mul_left_eq_self
      (fun y => c * (S.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1⁻¹ * y) * bP ν E m y)) (γ.1 * g)]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Ω
    · have := hb x
      rw [Set.indicator_of_mem hx] at this
      simp only [mul_assoc, inv_mul_cancel_left, Set.indicator_of_mem (hg x hx), one_mul]
      exact mul_le_mul_left this _
    · have := hb x
      rw [Set.indicator_of_notMem hx] at this
      simp [le_zero_iff.1 this]
theorem lintegral_enorm_eq_tsum_bP (hE : IsFundamentalDomain (Γ.subgroupOf N) E ν) (h1 : ∀ x, ‖χ x‖ = 1) (y) :
    ∫⁻ x, ‖m (x.1⁻¹ * y) * χ x‖ₑ ∂ν = ∑' δ : Γ.subgroupOf N, bP ν E m (δ.1.1 * y) := by
  simp only [enorm_mul_of_norm_eq_one (h1 _)]
  rw [← lintegral_inv_eq_self]
  simp only [bP]
  rw [fd_lsum hE (fun g => ‖m g‖ₑ)]
  simp
theorem exists_majorant_wN (hE : IsFundamentalDomain (Γ.subgroupOf N) E ν) (h1 : ∀ x, ‖χ x‖ = 1) (hr : RepsOf Γ N r)
    (Mj : Γ → ℝ≥0∞) : ∃ M' : ι → ℝ≥0∞, ∑' i, M' i = ∑' γ, Mj γ ∧
      ∀ g, (∀ γ : Γ, bP ν E m (γ.1 * g) ≤ Mj γ) → ∀ i, ‖wN ν χ m (r i * g)‖ₑ ≤ M' i := by
  refine ⟨fun i => ∑' δ, Mj (hr.equiv (i, δ)), by rw [← hr.equiv.tsum_eq, ENNReal.tsum_prod'],
    fun g hg i => ?_⟩
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [lintegral_enorm_eq_tsum_bP hE h1]
  refine ENNReal.tsum_le_tsum fun δ => ?_
  rw [← mul_assoc]
  exact hg (hr.equiv (i, δ))
theorem summable_of_enorm_le_of_tsum_ne_top {κ : Type} {f : κ → ℂ} {u : κ → ℝ≥0∞} (h : ∀ i, ‖f i‖ₑ ≤ u i) (hu : ∑' i, u i ≠ ∞) :
    Summable f := Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1
      (ne_top_of_le_ne_top hu (ENNReal.tsum_le_tsum h)))
theorem A_eq (hE : IsFundamentalDomain (Γ.subgroupOf N) E ν) (hr : RepsOf Γ N r) (hm : Measurable m)
    (hχ : Measurable χ) (h1 : ∀ x, ‖χ x‖ = 1) (hχΓ : ∀ δ : N, δ.1 ∈ Γ → ∀ x, χ (δ * x) = χ x) {g}
    (hU : UP Γ ν E m g ≠ ∞) : ∑' i, wN ν χ m (r i * g) = ∑' γ : Γ, bC ν E χ m (γ.1 * g) := by
  have sm : Summable fun γ : Γ => bC ν E χ m (γ.1 * g) := summable_of_enorm_le_of_tsum_ne_top (fun _ => enorm_bC_le_bP h1 _) hU
  rw [← hr.equiv.tsum_eq]
  refine (tsum_congr fun i => ?_).trans (hr.equiv.summable_iff.2 sm).tsum_prod.symm
  have hy : Integrable (fun x : N => m (x.1⁻¹ * (r i * g)) * χ x) ν := by
    refine ⟨((hm.comp (meas_inv_mul.comp measurable_prodMk_right)).mul hχ).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_enorm_eq_tsum_bP hE h1]
    refine lt_of_le_of_lt ?_ hU.lt_top
    rw [UP, ← hr.equiv.tsum_eq, ENNReal.tsum_prod']
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum i)
    refine tsum_congr fun δ => ?_
    rw [hr.equiv_val, mul_assoc]
  simp only [Function.comp, bC]
  rw [wN, hE.integral_eq_tsum' _ hy]
  refine tsum_congr fun δ => integral_congr_ae (ae_of_all _ fun e => ?_)
  show m ((δ.1⁻¹ * e : N).1⁻¹ * (r i * g)) * χ (δ.1⁻¹ * e) = m (e.1⁻¹ * (δ.1.1 * r i * g)) * χ e
  rw [hχΓ δ.1⁻¹ (inv_mem δ.2)]
  simp [mul_assoc]
theorem A_rep (hm : Measurable m) (hα : Measurable α) (rep : ∀ g, m g = ∫ x, α x * m (g * x) ∂μ)
    (hχ : Measurable χ) (h1 : ∀ x, ‖χ x‖ = 1) {g} (hU : ∫⁻ x, ‖α x‖ₑ * UP Γ ν E m (g * x) ∂μ ≠ ∞) :
    ∑' γ : Γ, bC ν E χ m (γ.1 * g) = ∫ x, α x * ∑' γ : Γ, bC ν E χ m (γ.1 * (g * x)) ∂μ := by
  have hb' := measurable_poincare_majorant (ν := ν) (E := E) hm
  have e : ∫⁻ x, ‖α x‖ₑ * UP Γ ν E m (g * x) ∂μ = ∑' γ : Γ, ∫⁻ x, ‖α x‖ₑ * bP ν E m (γ.1 * g * x) ∂μ := by
    rw [← lintegral_tsum (f := fun (γ : Γ) x => ‖α x‖ₑ * bP ν E m (γ.1 * g * x)) fun γ : Γ => (hα.enorm.mul (hb'.comp (measurable_const_mul (γ.1 * g)))).aemeasurable]
    simp only [UP, ← ENNReal.tsum_mul_left, mul_assoc]
  rw [e] at hU
  simp only [← tsum_mul_left]
  rw [integral_tsum (f := fun (γ : Γ) x => α x * bC ν E χ m (γ.1 * (g * x))) (fun γ : Γ => (hα.mul (((measurable_bC hm hχ).comp (measurable_const_mul γ.1)).comp
    (measurable_const_mul g))).aestronglyMeasurable)]
  · refine tsum_congr fun γ => ?_
    have hi : Integrable (Function.uncurry fun (e : N) x => α x * m (e.1⁻¹ * (γ.1 * g * x)) * χ e)
        ((ν.restrict E).prod μ) := by
      have hM : Measurable (Function.uncurry fun (e : N) x => α x * m (e.1⁻¹ * (γ.1 * g * x)) * χ e) := ((hα.comp measurable_snd).mul (hm.comp (measurable_inv_mul_mul (N := N) (γ.1 * g)))).mul
        (hχ.comp measurable_fst)
      refine ⟨hM.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hM.enorm.aemeasurable]
      simp only [Function.uncurry, enorm_mul_of_norm_eq_one (h1 _)]
      rw [lintegral_swap_poincare_majorant hm hα]
      exact (ENNReal.ne_top_of_tsum_ne_top hU γ).lt_top
    simp only [bC, ← integral_const_mul, ← mul_assoc]
    simp only [← mul_assoc] at hi
    rw [← integral_integral_swap hi]
    refine integral_congr_ae (ae_of_all _ fun e => ?_)
    simp only [integral_mul_const]
    rw [rep]
  · refine ne_top_of_le_ne_top hU (ENNReal.tsum_le_tsum fun γ => lintegral_mono fun x => ?_)
    simp only [enorm_mul, mul_assoc]
    exact mul_le_mul_right (enorm_bC_le_bP h1 _) _
theorem exists_repsOf (Γ U : Subgroup H) : ∃ (κ : Type) (r : κ → H), RepsOf Γ U r := by
  obtain ⟨Rp, h⟩ := exists_reps_left (U.subgroupOf Γ)
  refine ⟨Rp, fun i => i.1.1, fun i => i.1.2, fun γ hγ => ?_⟩
  obtain ⟨a, ⟨ha, x, hx, e⟩, hu⟩ := h ⟨γ, hγ⟩
  refine ⟨⟨a, ha⟩, ?_, fun b hb => Subtype.ext (hu b.1 ⟨b.2, ⟨γ, hγ⟩ * b.1⁻¹, hb, by simp⟩)⟩
  have : γ = x.1 * a.1 := congrArg Subtype.val e
  show γ * a.1⁻¹ ∈ U
  rw [this, mul_inv_cancel_right]; exact hx
theorem A_cusp {U : Subgroup H} {ν' : Measure U} [ν'.IsMulLeftInvariant] [SFinite ν'] {E' : Set U}
    (hE : IsFundamentalDomain (Γ.subgroupOf U) E' ν') (hm : Measurable m) (hχ : Measurable χ)
    (h1 : ∀ x, ‖χ x‖ = 1) (h0 : ∀ x y, ∫ u, m (x * u.1 * y) ∂ν' = 0) {g}
    (hU : ∫⁻ u in E', UP Γ ν E m (u.1 * g) ∂ν' ≠ ∞) :
    ∫ u in E', ∑' γ : Γ, bC ν E χ m (γ.1 * (u.1 * g)) ∂ν' = 0 := by
  obtain ⟨κ, r, hr⟩ := exists_repsOf Γ U
  have hc (x : H) : Measurable fun u : U => x * (u.1 * g) := by
    have : Continuous fun u : U => x * (u.1 * g) := by fun_prop
    exact this.measurable
  have hb' := measurable_poincare_majorant (ν := ν) (E := E) hm
  have hC := measurable_bC (ν := ν) (E := E) hm hχ
  simp only [UP] at hU
  rw [lintegral_tsum (f := fun (γ : Γ) (u : U) => bP ν E m (γ.1 * (u.1 * g))) fun γ : Γ => (hb'.comp (hc γ.1)).aemeasurable] at hU
  have hle (γ : Γ) : ∫⁻ u in E', ‖bC ν E χ m (γ.1 * (u.1 * g))‖ₑ ∂ν' ≤
      ∫⁻ u in E', bP ν E m (γ.1 * (u.1 * g)) ∂ν' := lintegral_mono fun u => enorm_bC_le_bP h1 _
  rw [integral_tsum (f := fun (γ : Γ) (u : U) => bC ν E χ m (γ.1 * (u.1 * g))) (fun γ : Γ => (hC.comp (hc γ.1)).aestronglyMeasurable)
    (ne_top_of_le_ne_top hU (ENNReal.tsum_le_tsum hle))]
  have sm : Summable fun γ : Γ => ∫ u in E', bC ν E χ m (γ.1 * (u.1 * g)) ∂ν' :=
    summable_of_enorm_le_of_tsum_ne_top (fun γ => (enorm_integral_le_lintegral_enorm _).trans (hle γ)) hU
  set e := hr.equiv.trans (Equiv.inv Γ)
  have ev (i δ) (u : U) : (e (i, δ)).1 * (u.1 * g) = (r i)⁻¹ * ((δ⁻¹ • u).1 * g) := by
    show (δ.1.1 * r i)⁻¹ * _ = _ * ((δ.1⁻¹ * u).1 * g)
    simp [mul_assoc]
  rw [← e.tsum_eq]
  rw [← e.tsum_eq, ENNReal.tsum_prod'] at hU
  refine (e.summable_iff.2 sm).tsum_prod.trans ((tsum_congr fun i => ?_).trans tsum_zero)
  have hf : ∫⁻ u, bP ν E m ((r i)⁻¹ * (u.1 * g)) ∂ν' ≠ ∞ := by
    rw [hE.lintegral_eq_tsum']
    simpa only [ev] using ENNReal.ne_top_of_tsum_ne_top hU i
  have hM : Measurable (Function.uncurry fun (u : U) (x : N) => m (x.1⁻¹ * ((r i)⁻¹ * (u.1 * g))) * χ x) := by
    have : Continuous fun p : U × N => p.2.1⁻¹ * ((r i)⁻¹ * (p.1.1 * g)) := by fun_prop
    exact (hm.comp this.measurable).mul (hχ.comp measurable_snd)
  have hi : Integrable (Function.uncurry fun (u : U) (x : N) => m (x.1⁻¹ * ((r i)⁻¹ * (u.1 * g))) * χ x)
      (ν'.prod (ν.restrict E)) := by
    refine ⟨hM.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hM.enorm.aemeasurable]
    simp only [Function.uncurry, enorm_mul_of_norm_eq_one (h1 _)]
    exact hf.lt_top
  simp only [Function.comp, ev]
  rw [← hE.integral_eq_tsum' (fun u => bC ν E χ m ((r i)⁻¹ * (u.1 * g))) hi.integral_prod_left]
  simp only [bC]
  rw [integral_integral_swap hi]
  simp only [integral_mul_const, ← mul_assoc, h0, zero_mul, integral_zero]
end SymplecticTransfer.PoincareSeriesBound
