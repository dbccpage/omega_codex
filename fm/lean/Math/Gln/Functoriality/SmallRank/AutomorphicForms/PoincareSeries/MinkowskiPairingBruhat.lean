import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Embeddings
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductFormula
section
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.WhittakerL2Bounds
section meas
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure X} {μ : Measure Y}
  [SFinite ν] [SFinite μ]
theorem eL2 (f : Y → ℂ) (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ = (∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  simp
theorem eLpNorm_two_sq₂ (f : Y → ℂ) (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
  rw [eL2 f hf, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
theorem cs {α : X → ℂ} (hα : AEStronglyMeasurable α ν) {F : X → Y → ℂ}
    (hF : Measurable (Function.uncurry F)) {B : ℝ≥0∞} (hB : ∀ x, α x ≠ 0 → eLpNorm (F x) 2 μ ≤ B) :
    eLpNorm (fun y => ∫ x, α x * F x y ∂ν) 2 μ ≤ (∫⁻ x, ‖α x‖ₑ ∂ν) * B := by
  set A := ∫⁻ x, ‖α x‖ₑ ∂ν with hA
  have h1 : ∀ y, ‖∫ x, α x * F x y ∂ν‖ₑ ^ 2 ≤ A * ∫⁻ x, ‖α x‖ₑ * ‖F x y‖ₑ ^ 2 ∂ν := fun y => by
    have m : Measurable fun x => F x y := hF.comp measurable_prodMk_right
    have := ENNReal.lintegral_mul_norm_pow_le (μ := ν) (f := fun x => ‖α x‖ₑ)
      (g := fun x => ‖α x‖ₑ * ‖F x y‖ₑ ^ 2) hα.enorm (hα.enorm.mul (m.enorm.pow_const 2).aemeasurable)
      (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have e : ∀ a b : ℝ≥0∞, a ^ (1 / 2 : ℝ) * (a * b ^ 2) ^ (1 / 2 : ℝ) = a * b := fun a b => by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), show a * (a * b ^ 2) = (a * b) ^ 2 by ring,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    simp only [e] at this
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at this
    have h2 : ‖∫ x, α x * F x y ∂ν‖ₑ ≤ ∫⁻ x, ‖α x‖ₑ * ‖F x y‖ₑ ∂ν := by
      simpa only [enorm_mul] using enorm_integral_le_lintegral_enorm (μ := ν) fun x => α x * F x y
    refine (pow_le_pow_left' (h2.trans this) 2).trans_eq ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num; rfl
  have hm : AEMeasurable (Function.uncurry fun x y => ‖α x‖ₑ * ‖F x y‖ₑ ^ 2) (ν.prod μ) :=
    (hα.enorm.comp_fst).mul (hF.enorm.pow_const 2).aemeasurable
  have h3 : ∫⁻ y, ∫⁻ x, ‖α x‖ₑ * ‖F x y‖ₑ ^ 2 ∂ν ∂μ ≤ A * B ^ 2 := by
    rw [← lintegral_lintegral_swap hm, hA, ← lintegral_mul_const'' _ hα.enorm]
    refine lintegral_mono fun x => ?_
    by_cases h : α x = 0
    · simp [h]
    · rw [lintegral_const_mul' _ _ enorm_ne_top,
        ← eLpNorm_two_sq₂ (F x) (hF.comp measurable_prodMk_left).aestronglyMeasurable]
      exact mul_le_mul_right (pow_le_pow_left' (hB x h) 2) _
  refine (ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num)).1 ?_
  have hi : AEStronglyMeasurable (fun y => ∫ x, α x * F x y ∂ν) μ :=
    (hα.comp_fst.mul hF.aestronglyMeasurable).prod_swap.integral_prod_right'
  rw [eLpNorm_two_sq₂ _ hi]
  refine (lintegral_mono h1).trans ?_
  erw [lintegral_const_mul'' _ hm.lintegral_prod_left']
  calc _ ≤ A * (A * B ^ 2) := mul_le_mul_right h3 _
    _ = _ := by ring
theorem holder {u f : Y → ℂ} (hu : AEStronglyMeasurable u μ) (hf : AEStronglyMeasurable f μ) :
    ∫⁻ y, ‖u y‖ₑ * ‖f y‖ₑ ∂μ ≤ eLpNorm u 2 μ * eLpNorm f 2 μ := by
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hu.enorm hf.enorm
  rw [eL2 _ hu, eL2 _ hf]; simpa using this
theorem pair_int {α : X → ℂ} (hα : Integrable α ν) {F : X → Y → ℂ}
    (hF : Measurable (Function.uncurry F)) {B : ℝ≥0∞} (hB' : B ≠ ⊤)
    (hB : ∀ x, α x ≠ 0 → eLpNorm (F x) 2 μ ≤ B) {u : Y → ℂ} (hu : MemLp u 2 μ) :
    Integrable (Function.uncurry fun x y => α x * (F x y * u y)) (ν.prod μ) := by
  have hm : AEStronglyMeasurable (Function.uncurry fun x y => α x * (F x y * u y)) (ν.prod μ) :=
    hα.1.comp_fst.mul (hF.aestronglyMeasurable.mul hu.aestronglyMeasurable.comp_snd)
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm.enorm]
  refine lt_of_le_of_lt (lintegral_mono (g := fun x => ‖α x‖ₑ * (B * eLpNorm u 2 μ)) fun x => ?_) ?_
  · by_cases h : α x = 0
    · simp [h]
    · simp only [Function.uncurry, enorm_mul]
      rw [lintegral_const_mul' _ _ enorm_ne_top]
      refine mul_le_mul_right ((holder ?_ hu.aestronglyMeasurable).trans (mul_le_mul_left (hB x h) _)) _
      exact (hF.comp measurable_prodMk_left).aestronglyMeasurable
  · rw [lintegral_mul_const'' _ hα.1.enorm]
    exact ENNReal.mul_lt_top hα.2 (ENNReal.mul_lt_top hB'.lt_top hu)
theorem pair {α : X → ℂ} (hα : Integrable α ν) {F : X → Y → ℂ}
    (hF : Measurable (Function.uncurry F)) {B : ℝ≥0∞} (hB' : B ≠ ⊤)
    (hB : ∀ x, α x ≠ 0 → eLpNorm (F x) 2 μ ≤ B) {u : Y → ℂ} (hu : MemLp u 2 μ) :
    ∫ y, (∫ x, α x * F x y ∂ν) * u y ∂μ = ∫ x, α x * ∫ y, F x y * u y ∂μ ∂ν := by
  simp_rw [← integral_mul_const, ← integral_const_mul, mul_assoc]
  exact (integral_integral_swap (pair_int hα hF hB' hB hu)).symm
theorem approx {α : X → ℂ} (hα : Integrable α ν) {F : X → Y → ℂ}
    (hF : Measurable (Function.uncurry F)) {B : ℝ≥0∞} (hB' : B ≠ ⊤)
    (hB : ∀ x, eLpNorm (F x) 2 μ ≤ B) (σ : Submodule ℂ (Y → ℂ)) (hσ : ∀ x, F x ∈ σ)
    (hI : MemLp (fun y => ∫ x, α x * F x y ∂ν) 2 μ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ φ' ∈ σ, eLpNorm ((fun y => ∫ x, α x * F x y ∂ν) - φ') 2 μ < ε := by
  let S : Submodule ℂ (Lp ℂ 2 μ) :=
    { carrier := {f | ∃ φ ∈ σ, f =ᵐ[μ] φ}
      zero_mem' := ⟨0, zero_mem _, Lp.coeFn_zero _ _ _⟩
      add_mem' := fun {a b} ⟨φ, h, e⟩ ⟨φ', h', e'⟩ => ⟨φ + φ', add_mem h h', (Lp.coeFn_add a b).trans (e.add e')⟩
      smul_mem' := fun c a ⟨φ, h, e⟩ => ⟨c • φ, σ.smul_mem c h, (Lp.coeFn_smul c a).trans (e.const_smul c)⟩ }
  have hmem : hI.toLp _ ∈ S.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro u hu
    have hu' : MemLp (fun y => starRingEnd ℂ (u y)) 2 μ := (Lp.memLp u).star
    have key : ∀ (f : Y → ℂ) (hf : MemLp f 2 μ), inner ℂ u (hf.toLp f) =
        ∫ y, f y * starRingEnd ℂ (u y) ∂μ := fun f hf => by
      rw [L2.inner_def]
      refine integral_congr_ae ((hf.coeFn_toLp).mono fun y hy => ?_)
      simp [hy]
    rw [key, pair hα hF hB' (fun x _ => hB x) hu']
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    have hx : MemLp (F x) 2 μ :=
      (hB x).trans_lt hB'.lt_top
    have := (Submodule.mem_orthogonal' _ _).1 hu (hx.toLp _) ⟨F x, hσ x, hx.coeFn_toLp⟩
    simp [← key _ hx, this]
  obtain ⟨f, ⟨φ, h, e⟩, hd⟩ := EMetric.mem_closure_iff.1 hmem ε hε
  refine ⟨φ, h, ?_⟩
  rw [Lp.edist_def] at hd
  rwa [eLpNorm_congr_ae (hI.coeFn_toLp.sub e)] at hd
theorem riesz_scheffe {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {f : ι → Y → ℂ} {g : Y → ℂ}
    (hf : ∀ i, Measurable (f i)) (hg : MemLp g 2 μ) (hgm : Measurable g)
    (hn : ∀ i, eLpNorm (f i) 2 μ = eLpNorm g 2 μ)
    (ht : ∀ y, Tendsto (fun i => f i y) l (𝓝 (g y))) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ i in l, eLpNorm (g - f i) 2 μ ≤ ε := by
  set N := ∫⁻ y, ‖g y‖ₑ ^ 2 ∂μ with hN
  have hNt : N ≠ ⊤ := by rw [hN, ← eLpNorm_two_sq₂ _ hg.aestronglyMeasurable]; exact ENNReal.pow_ne_top hg.ne
  have par : ∀ a b : ℂ, ‖a + b‖ₑ ^ 2 + ‖a - b‖ₑ ^ 2 = 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := fun a b => by
    have := parallelogram_law_with_nnnorm ℂ a b
    simp only [enorm, ← ENNReal.coe_pow, ← ENNReal.coe_add, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul,
      ENNReal.coe_inj]
    simp only [sq] at this ⊢
    rw [this]; ring
  have h1 : ∀ i, ∫⁻ y, ‖g y + f i y‖ₑ ^ 2 ∂μ + ∫⁻ y, ‖g y - f i y‖ₑ ^ 2 ∂μ = 4 * N := fun i => by
    rw [← lintegral_add_left (f := fun y => ‖g y + f i y‖ₑ ^ 2) ((hgm.add (hf i)).enorm.pow_const 2)]
    simp only [par]
    rw [lintegral_add_left ((hgm.enorm.pow_const 2).const_mul 2), lintegral_const_mul' _ _ (by simp),
      lintegral_const_mul' _ _ (by simp), ← eLpNorm_two_sq₂ (f i) (hf i).aestronglyMeasurable, hn,
      eLpNorm_two_sq₂ _ hg.aestronglyMeasurable, ← hN]; ring
  rcases l.eq_or_neBot with rfl | hl
  · simp
  have h2 : 4 * N ≤ liminf (fun i => ∫⁻ y, ‖g y + f i y‖ₑ ^ 2 ∂μ) l := by
    refine le_trans (le_of_eq ?_) (lintegral_liminf_le fun i => (hgm.add (hf i)).enorm.pow_const 2)
    rw [hN, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun y => ?_
    have : Tendsto (fun i => ‖g y + f i y‖ₑ ^ 2) l (𝓝 (‖g y + g y‖ₑ ^ 2)) :=
      ENNReal.Tendsto.pow ((ht y).const_add _).enorm
    rw [this.liminf_eq, ← two_mul, enorm_mul, mul_pow]
    congr 1; simp [enorm]; norm_num
  have h4 : 4 * N ≠ ⊤ := ENNReal.mul_ne_top (by simp) hNt
  by_cases h0 : 4 * N = 0
  · refine Eventually.of_forall fun i => ?_
    have := h1 i
    rw [h0, add_eq_zero] at this
    rw [eL2 _ (hg.aestronglyMeasurable.sub (hf i).aestronglyMeasurable)]; simp [this.2]
  have h3 : 4 * N - ε ^ 2 < liminf (fun i => ∫⁻ y, ‖g y + f i y‖ₑ ^ 2 ∂μ) l :=
    (ENNReal.sub_lt_self h4 h0 (pow_ne_zero 2 hε.ne')).trans_le h2
  filter_upwards [eventually_lt_of_lt_liminf h3] with i hi
  refine (ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num)).1 ?_
  rw [eLpNorm_two_sq₂ _ (hg.aestronglyMeasurable.sub (hf i).aestronglyMeasurable)]
  have ha : ∫⁻ y, ‖g y + f i y‖ₑ ^ 2 ∂μ ≠ ⊤ := ne_top_of_le_ne_top h4 (h1 i ▸ le_self_add)
  refine (ENNReal.add_le_add_iff_left ha).1 ?_
  simp only [Pi.sub_apply]
  rw [h1 i]
  exact tsub_le_iff_right.1 hi.le
end meas
end SymplecticTransfer.WhittakerL2Bounds
end
end
section
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.WhittakerL2Bounds
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
section fd
variable {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {D : Set H}
theorem isFundamentalDomain_preimage_mul_right (hD : IsFundamentalDomain Γ D μ) (y : H) : IsFundamentalDomain Γ ((· * y) ⁻¹' D) μ :=
  hD.preimage_of_equiv (measurePreserving_mul_right μ y).quasiMeasurePreserving
    Function.bijective_id fun g x => mul_assoc g.1 x y
theorem setLIntegral_fundamentalDomain_mul_right (hD : IsFundamentalDomain Γ D μ) {f : H → ℝ≥0∞} (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g)
    (y : H) : ∫⁻ x in D, f (x * y) ∂μ = ∫⁻ x in D, f x ∂μ := by
  rw [hD.setLIntegral_eq (isFundamentalDomain_preimage_mul_right hD y) (fun x => f (x * y))
    fun g x => by show f (g.1 * x * y) = _; rw [mul_assoc, hf _ g.2]]
  exact (measurePreserving_mul_right μ y).setLIntegral_comp_preimage_emb
    (measurableEmbedding_mulRight y) f D
theorem setIntegral_fundamentalDomain_mul_right (hD : IsFundamentalDomain Γ D μ) {f : H → ℂ} (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g)
    (y : H) : ∫ x in D, f (x * y) ∂μ = ∫ x in D, f x ∂μ := by
  rw [hD.setIntegral_eq (isFundamentalDomain_preimage_mul_right hD y) (f := fun x => f (x * y))
    fun g x => by show f (g.1 * x * y) = _; rw [mul_assoc, hf _ g.2]]
  exact (measurePreserving_mul_right μ y).setIntegral_preimage_emb
    (measurableEmbedding_mulRight y) f D
theorem eLpNorm_mul_right_restrict (hD : IsFundamentalDomain Γ D μ) {f : H → ℂ} (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g)
    (y : H) : eLpNorm (fun x => f (x * y)) 2 (μ.restrict D) = eLpNorm f 2 (μ.restrict D) := by
  have hm : AEStronglyMeasurable (fun x => f (x * y)) (μ.restrict D) ↔ AEStronglyMeasurable f (μ.restrict D) :=
    (hD.aestronglyMeasurable_on_iff (isFundamentalDomain_preimage_mul_right hD y) (f := fun x => f (x * y))
      fun g x => by show f (g.1 * x * y) = _; rw [mul_assoc, hf _ g.2]).trans
      (((measurePreserving_mul_right μ y).restrict_preimage_emb (measurableEmbedding_mulRight y)
        D).aestronglyMeasurable_comp_iff (measurableEmbedding_mulRight y) (g := f))
  by_cases h0 : AEStronglyMeasurable f (μ.restrict D)
  · rw [eL2 _ (hm.2 h0), eL2 _ h0, setLIntegral_fundamentalDomain_mul_right hD (f := fun x => ‖f x‖ₑ ^ 2) fun γ h g => by rw [hf γ h]]
  · rw [eLpNorm_of_not_aestronglyMeasurable h0, eLpNorm_of_not_aestronglyMeasurable (mt hm.1 h0)]
theorem lint_count (hD : IsFundamentalDomain Γ D μ) {S : Set H} (hS : MeasurableSet S) {N : ℝ}
    (h : ∀ x, {γ : Γ | γ.1 * x ∈ S}.Finite ∧ ({γ : Γ | γ.1 * x ∈ S}.ncard : ℝ) ≤ N)
    {f : H → ℝ≥0∞} (hm : Measurable f) (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) :
    ∫⁻ x in S, f x ∂μ ≤ ENNReal.ofReal N * ∫⁻ x in D, f x ∂μ := by
  rw [← lintegral_indicator hS, hD.lintegral_eq_tsum'', ← lintegral_tsum, ← lintegral_const_mul' _ _ (by simp)]
  · refine lintegral_mono fun x => ?_
    have e : ∀ γ : Γ, S.indicator f (γ • x) = {γ : Γ | γ.1 * x ∈ S}.indicator (fun _ => f x) γ := fun γ => by
      by_cases hx : γ.1 * x ∈ S
      · rw [Set.indicator_of_mem (by exact hx), Set.indicator_of_mem (by exact hx)]; exact hf _ γ.2 x
      · rw [Set.indicator_of_notMem (by exact hx), Set.indicator_of_notMem (by exact hx)]
    simp only [e]
    rw [← tsum_subtype, ENNReal.tsum_set_const]
    refine mul_le_mul_left ?_ _
    rw [← (h x).1.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (h x).2
  · exact fun γ => ((hm.indicator hS).comp (measurable_const_mul γ.1)).aemeasurable
theorem zero_of_norm (hD : IsFundamentalDomain Γ D μ) {f : H → ℂ} (hc : Continuous f)
    (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) (h : ∫⁻ x in D, ‖f x‖ₑ ^ 2 ∂μ = 0) : f = 0 := by
  have hm : Measurable fun x => ‖f x‖ₑ ^ 2 := hc.measurable.enorm.pow_const 2
  have : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = 0 := by
    rw [hD.lintegral_eq_tsum'']
    refine ENNReal.tsum_eq_zero.2 fun γ => Eq.trans (lintegral_congr fun x => ?_) h
    show ‖f (γ.1 * x)‖ₑ ^ 2 = _
    rw [hf _ γ.2]
  rw [lintegral_eq_zero_iff hm] at this
  refine (Continuous.ae_eq_iff_eq μ hc continuous_const).1 (this.mono fun x hx => ?_)
  have : f x = 0 := by simpa using hx
  exact this
theorem eventually_eLpNorm_sub_mul_right_le (hD : IsFundamentalDomain Γ D μ) {f : H → ℂ} (hc : Continuous f)
    (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) (h2 : MemLp f 2 (μ.restrict D)) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 (1 : H), eLpNorm (f - fun x => f (x * y)) 2 (μ.restrict D) ≤ ε :=
  riesz_scheffe (fun y => (hc.comp (continuous_mul_const y)).measurable) h2 hc.measurable (eLpNorm_mul_right_restrict hD hf)
    (fun x => by simpa [Function.comp_def] using (hc.comp (continuous_const_mul x)).tendsto 1) ε hε
end fd
section conv
variable {X : Type} [MeasurableSpace X]
def conv (ν : Measure X) (j : X → H) (α : X → ℂ) (φ : H → ℂ) (g : H) : ℂ := ∫ x, α x * φ (g * j x) ∂ν
def LocallyBoundedOnSupport (j : X → H) (α : X → ℂ) (φ : H → ℂ) : Prop :=
  ∀ K, IsCompact K → ∃ C, ∀ g ∈ K, ∀ x, α x ≠ 0 → ‖φ (g * j x)‖ ≤ C
theorem LocallyBoundedOnSupport.of_bdd {j : X → H} {α : X → ℂ} {φ : H → ℂ} (h : ∃ C, ∀ g, ‖φ g‖ ≤ C) : LocallyBoundedOnSupport j α φ :=
  fun _ _ => h.imp fun _ h _ _ _ _ => h _
theorem LocallyBoundedOnSupport.of_cpt {α : H → ℂ} {φ : H → ℂ} (h : HasCompactSupport α) (hc : Continuous φ) :
    LocallyBoundedOnSupport id α φ := fun K hK => by
  obtain ⟨C, hC⟩ := (hK.mul h).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun g hg x hx => hC _ (Set.mul_mem_mul hg (subset_tsupport _ hx))⟩
variable {ν : Measure X} [SFinite ν] {j : X → H} {α : X → ℂ} {φ : H → ℂ}
theorem LocallyBoundedOnSupport.le {C : ℝ} {a z : ℂ} (h : a ≠ 0 → ‖z‖ ≤ C) : ‖a * z‖ ≤ ‖a‖ * C := by
  by_cases e : a = 0
  · simp [e]
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h e) (norm_nonneg _)
theorem measurable_uncurry_mul_right (hj : Measurable j) (hc : Continuous φ) :
    Measurable (Function.uncurry fun x g => φ (g * j x)) :=
  hc.measurable.comp (measurable_snd.mul (hj.comp measurable_fst))
theorem conv_int (hj : Measurable j) (hα : Integrable α ν) (hc : Continuous φ) (h : LocallyBoundedOnSupport j α φ) (g : H) :
    Integrable (fun x => α x * φ (g * j x)) ν := by
  obtain ⟨C, hC⟩ := h {g} isCompact_singleton
  exact (hα.norm.mul_const C).mono'
    (hα.1.mul (hc.measurable.comp (hj.const_mul g)).aestronglyMeasurable)
    (Eventually.of_forall fun x => LocallyBoundedOnSupport.le (hC g rfl x))
theorem conv_cont (hj : Measurable j) (hα : Integrable α ν) (hc : Continuous φ) (h : LocallyBoundedOnSupport j α φ) :
    Continuous (conv ν j α φ) := continuous_iff_continuousAt.2 fun g₀ => by
  obtain ⟨K, hK, hg⟩ := exists_compact_mem_nhds g₀
  obtain ⟨C, hC⟩ := h K hK
  refine continuousAt_of_dominated (bound := fun x => ‖α x‖ * C) (Eventually.of_forall fun g =>
    (conv_int hj hα hc h g).1) ?_ (hα.norm.mul_const C) (Eventually.of_forall fun x => ?_)
  · filter_upwards [hg] with g hg using Eventually.of_forall fun x => LocallyBoundedOnSupport.le (hC g hg x)
  · exact (continuous_const.mul (hc.comp (continuous_mul_const _))).continuousAt
theorem conv_bdd (hα : Integrable α ν) (h : ∃ C, ∀ g, ‖φ g‖ ≤ C) : ∃ C, ∀ g, ‖conv ν j α φ g‖ ≤ C := by
  obtain ⟨C, hC⟩ := h
  exact ⟨_, fun g => norm_integral_le_of_norm_le (hα.norm.mul_const C)
    (Eventually.of_forall fun x => LocallyBoundedOnSupport.le fun _ => hC _)⟩
theorem conv_inv {γ : H} (hf : ∀ g, φ (γ * g) = φ g) (g : H) : conv ν j α φ (γ * g) = conv ν j α φ g := by
  simp only [conv, mul_assoc, hf]
theorem fubini_integral_conv_mul_swap (hj : Measurable j) (hα : Integrable α ν) (hc : Continuous φ) (h : LocallyBoundedOnSupport j α φ)
    {U : Subgroup H} {ρ : Measure U} {E K : Set U} (hE : ρ E = 1) (hK : IsCompact K) (hEK : E ⊆ K)
    (hEm : NullMeasurableSet E ρ) {c : U → ℂ} (cm : Measurable c) (c1 : ∀ u, ‖c u‖ ≤ 1) (g : H) :
    ∫ u in E, conv ν j α φ (u.1 * g) * c u ∂ρ = ∫ x, α x * ∫ u in E, φ (u.1 * (g * j x)) * c u ∂ρ ∂ν := by
  have : IsFiniteMeasure (ρ.restrict E) := ⟨by simp [hE]⟩
  obtain ⟨C, hC⟩ := h _ (hK.image (continuous_subtype_val.mul (continuous_const (y := g))))
  have hm : Measurable (Function.uncurry fun x (u : U) => φ (u.1 * (g * j x))) :=
    hc.measurable.comp ((measurable_subtype_coe.comp measurable_snd).mul
      ((hj.comp measurable_fst).const_mul g))
  have := pair (ν := ν) (μ := ρ.restrict E) hα hm (B := ENNReal.ofReal C) (by simp) (u := c) ?_
    (MemLp.of_bound cm.aestronglyMeasurable 1 (Eventually.of_forall c1))
  · simpa only [conv, mul_assoc] using this
  · intro x hx
    refine (eLpNorm_le_of_ae_bound (f := fun u : U => φ (u.1 * (g * j x))) (C := C)
      (hm.comp measurable_prodMk_left).aestronglyMeasurable ?_).trans (by simp [hE])
    filter_upwards [ae_restrict_mem₀ hEm] with u hu
    rw [← mul_assoc]; exact hC _ ⟨u, hEK hu, rfl⟩ x hx
theorem conv_cusp (hj : Measurable j) (hα : Integrable α ν) (hc : Continuous φ) (h : LocallyBoundedOnSupport j α φ)
    {Γ : Subgroup H} {𝒩 : Set (Subgroup H)} (hφ : Cuspidal Γ 𝒩 φ) : Cuspidal Γ 𝒩 (conv ν j α φ) := by
  intro U hU ρ E q g
  obtain ⟨K, hK, hEK⟩ := q.2.2.2
  have := fubini_integral_conv_mul_swap hj hα hc h q.2.2.1 hK hEK q.2.1.nullMeasurableSet (c := fun _ => 1)
    measurable_const (by simp) g
  simpa [hφ U hU ρ E q] using this
variable {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {D : Set H} {𝒩 : Set (Subgroup H)}
theorem conv_C2 (hD : IsFundamentalDomain Γ D μ) (hj : Measurable j) (hα : Integrable α ν)
    (h : LocallyBoundedOnSupport j α φ) (hφ : φ ∈ C2 Γ 𝒩 μ D) : conv ν j α φ ∈ C2 Γ 𝒩 μ D :=
  ⟨conv_cont hj hα hφ.1 h, fun γ hγ => conv_inv (hφ.2.1 γ hγ),
    (cs hα.1 (measurable_uncurry_mul_right hj hφ.1)
      fun x _ => (eLpNorm_mul_right_restrict hD hφ.2.1 (j x)).le).trans_lt (ENNReal.mul_lt_top hα.2 hφ.2.2.1),
    conv_cusp hj hα hφ.1 h hφ.2.2.2⟩
theorem conv_mem (hD : IsFundamentalDomain Γ D μ) (hj : Measurable j) (hα : Integrable α ν)
    (h : LocallyBoundedOnSupport j α φ) {σ : Submodule ℂ (H → ℂ)} (hσ : ClosedInv Γ 𝒩 μ D σ) (hφ : φ ∈ σ) :
    conv ν j α φ ∈ σ :=
  have c := hσ.1 hφ
  hσ.2.2 _ (conv_C2 hD hj hα h c) (approx hα (measurable_uncurry_mul_right hj c.1) c.2.2.1.ne
    (fun x => (eLpNorm_mul_right_restrict hD c.2.1 (j x)).le) σ (fun x => hσ.2.1 (j x) φ hφ) (conv_C2 hD hj hα h c).2.2.1)
end conv
theorem bruhat (hB : InBruhat) (μ : Measure H) [μ.IsHaarMeasure] {N : Subgroup H}
    (hN : IsClosed (N : Set H)) (ν : Measure N) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {f : H → ℂ} (hc : Continuous f) (hf : Integrable f μ) (h0 : ∀ x, ∫ a, f (a.1 * x) ∂ν = 0) :
    ∫ x, f x ∂μ = 0 := by
  have := locallyCompactSpace_closed_subgroup hN
  have := haar_inv_of_right ν
  obtain ⟨β, βc, hβ⟩ := hB H N hN ν inferInstance inferInstance
  have bm : Measurable fun p : H × N => β (p.2.1 * p.1) :=
    βc.measurable.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst)
  have b1 : ∀ x, ∫ a : N, ((β (a.1 * x) : ℝ) : ℂ) ∂ν = 1 := fun x => by
    rw [integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae (f := fun a : N => (β (a.1 * x) : ℝ))
      (Eventually.of_forall fun a => NNReal.coe_nonneg _)
      (bm.comp measurable_prodMk_left).coe_nnreal_real.aestronglyMeasurable]
    simp [hβ]
  have hm : Measurable (Function.uncurry fun x (a : N) => f x * ((β (a.1 * x) : ℝ) : ℂ)) :=
    (hc.measurable.comp measurable_fst).mul (Complex.measurable_ofReal.comp bm.coe_nnreal_real)
  have i1 : Integrable (Function.uncurry fun x (a : N) => f x * ((β (a.1 * x) : ℝ) : ℂ)) (μ.prod ν) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.enorm.aemeasurable]
    refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) hf.2
    simp only [Function.uncurry, enorm_mul]
    rw [lintegral_const_mul' _ _ enorm_ne_top]
    simp [enorm, hβ]
  have hm2 : Measurable (Function.uncurry fun x (a : N) => f (a.1⁻¹ * x) * ((β x : ℝ) : ℂ)) :=
    (hc.measurable.comp ((measurable_subtype_coe.comp measurable_snd).inv.mul measurable_fst)).mul
      (Complex.measurable_ofReal.comp (βc.measurable.comp measurable_fst).coe_nnreal_real)
  have i2 : Integrable (Function.uncurry fun x (a : N) => f (a.1⁻¹ * x) * ((β x : ℝ) : ℂ)) (μ.prod ν) := by
    refine ⟨hm2.aestronglyMeasurable, ?_⟩
    have := i1.2
    rw [HasFiniteIntegral, lintegral_prod_symm _ hm.enorm.aemeasurable] at this
    rw [HasFiniteIntegral, lintegral_prod_symm _ hm2.enorm.aemeasurable]
    refine lt_of_eq_of_lt (lintegral_congr fun a => ?_) this
    rw [← lintegral_mul_left_eq_self _ a.1]
    simp [Function.uncurry]
  calc ∫ x, f x ∂μ = ∫ x, ∫ a : N, f x * ((β (a.1 * x) : ℝ) : ℂ) ∂ν ∂μ := by
        simp only [integral_const_mul, b1, mul_one]
    _ = ∫ a : N, ∫ x, f (a.1⁻¹ * x) * ((β x : ℝ) : ℂ) ∂μ ∂ν := by
        rw [integral_integral_swap i1]
        refine integral_congr_ae (Eventually.of_forall fun a => ?_)
        show _ = ∫ x, f (a.1⁻¹ * x) * ((β x : ℝ) : ℂ) ∂μ
        rw [← integral_mul_left_eq_self (fun x => f (a.1⁻¹ * x) * ((β x : ℝ) : ℂ)) a.1]
        simp
    _ = 0 := by
        rw [← integral_integral_swap i2]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
        show ∫ a : N, f (a.1⁻¹ * x) * ((β x : ℝ) : ℂ) ∂ν = 0
        rw [integral_mul_const, ← integral_inv_eq_self]
        simp [h0]
end SymplecticTransfer.WhittakerL2Bounds
end
end
section
open NumberField MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.WhittakerL2Bounds
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) {φ φ' : GA F S0 n → ℂ}
theorem E_fin : IsFiniteMeasure (m.ν.restrict m.E) := ⟨by simp [m.q.2.2.1]⟩
theorem W_int (hc : Continuous φ) (g : GA F S0 n) :
    Integrable (fun u : adelicUnipotentRadicalSp S0 (wtB n) => φ (u.1 * g) * ψ.N u.1) (m.ν.restrict m.E) := by
  obtain ⟨K, hK, hE⟩ := m.q.2.2.2
  have := m.q.1
  exact (ContinuousOn.integrableOn_compact hK ((hc.comp (continuous_subtype_val.mul
    continuous_const)).mul (ψ.N_cont.comp continuous_subtype_val)).continuousOn).mono_set hE
theorem W_sub (hc : Continuous φ) (hc' : Continuous φ') (g : GA F S0 n) :
    Wφ ψ m (φ - φ') g = Wφ ψ m φ g - Wφ ψ m φ' g := by
  simp only [Wφ, Pi.sub_apply, sub_mul]
  exact integral_sub (W_int ψ m hc g) (W_int ψ m hc' g)
theorem W_add (hc : Continuous φ) (hc' : Continuous φ') (g : GA F S0 n) :
    Wφ ψ m (φ + φ') g = Wφ ψ m φ g + Wφ ψ m φ' g := by
  simp only [Wφ, Pi.add_apply, add_mul]
  exact integral_add (W_int ψ m hc g) (W_int ψ m hc' g)
theorem W_smul (c : ℂ) (g : GA F S0 n) : Wφ ψ m (c • φ) g = c * Wφ ψ m φ g := by
  simp only [Wφ, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
theorem W_le {g : GA F S0 n} {C : ℝ} (h : ∀ u ∈ m.E, ‖φ (u.1 * g)‖ ≤ C) : ‖Wφ ψ m φ g‖ ≤ C := by
  have := E_fin m
  refine (norm_integral_le_of_norm_le_const (C := C) ?_).trans (by simp [Measure.real, m.q.2.2.1])
  filter_upwards [ae_restrict_mem₀ m.q.2.1.nullMeasurableSet] with u hu
  rw [norm_mul, ψ.N_norm, mul_one]; exact h u hu
theorem W_cont (hc : Continuous φ) : Continuous (Wφ ψ m φ) := by
  obtain ⟨K, hK, hE⟩ := m.q.2.2.2
  have := E_fin m
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  obtain ⟨L, hL, hg⟩ := exists_compact_mem_nhds g₀
  obtain ⟨C, hC⟩ := ((hK.image continuous_subtype_val).mul hL).exists_bound_of_continuousOn hc.continuousOn
  refine continuousAt_of_dominated (bound := fun _ => C) (Eventually.of_forall fun g =>
    (W_int ψ m hc g).1) ?_ (integrable_const C) (Eventually.of_forall fun x => ?_)
  · filter_upwards [hg] with g hg
    filter_upwards [ae_restrict_mem₀ m.q.2.1.nullMeasurableSet] with u hu
    rw [norm_mul, ψ.N_norm, mul_one]; exact hC _ (Set.mul_mem_mul ⟨u, hE hu, rfl⟩ hg)
  · exact ((hc.comp (continuous_const_mul _)).mul continuous_const).continuousAt
theorem W_left (hM : InMeas m) (hf : ∀ γ ∈ ΓG S0 n, ∀ g, φ (γ * g) = φ g) {a : GA F S0 n}
    (ha : a ∈ adelicUnipotentRadicalSp S0 (wtB n)) (g : GA F S0 n) : Wφ ψ m φ (a * g) = (ψ.N a)⁻¹ * Wφ ψ m φ g := by
  have := m.q.1
  have := hM.2.1 _ m.ν m.q.1
  have := setIntegral_fundamentalDomain_mul_right m.q.2.1 (f := fun u : adelicUnipotentRadicalSp S0 (wtB n) => φ (u.1 * g) * ψ.N u.1) (fun γ h u => by
    have h' : γ.1 ∈ ΓG S0 n := h
    simp only [Subgroup.coe_mul, mul_assoc, hf _ h', ψ.N_mul γ.2 u.2, ψ.N_Γ h', one_mul]) ⟨a, ha⟩
  rw [Wφ, Wφ, ← this, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [Subgroup.coe_mul, mul_assoc, ψ.N_mul u.2 ha]
  field_simp [ψ.N_ne a]
theorem W_conv {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν] {j : X → GA F S0 n} {α : X → ℂ}
    (hj : Measurable j) (hα : Integrable α ν) (hc : Continuous φ) (h : LocallyBoundedOnSupport j α φ) (g : GA F S0 n) :
    Wφ ψ m (conv ν j α φ) g = ∫ x, α x * Wφ ψ m φ (g * j x) ∂ν := by
  obtain ⟨K, hK, hE⟩ := m.q.2.2.2
  exact fubini_integral_conv_mul_swap hj hα hc h m.q.2.2.1 hK hE m.q.2.1.nullMeasurableSet
    (ψ.N_cont.comp continuous_subtype_val).measurable (fun u => (ψ.N_norm _).le) g
theorem exists_bdd (hd : StDense m) {σ} (hσ : IsCusp m σ) (hg : Generic ψ m σ) : ∃ φ ∈ σ,
    (∃ C, ∀ g, ‖φ g‖ ≤ C) ∧ IsOpen {h : FiniteAdelicSymplecticGroup F S0 n | rt (1, h) φ = φ} ∧ Wφ ψ m φ 1 ≠ 0 := by
  obtain ⟨φ, h, h0⟩ := hg
  obtain ⟨K, hK, hE⟩ := m.q.2.2.2
  obtain ⟨φ', h', b, o, -, e⟩ := hd σ hσ φ h _ (hK.image continuous_subtype_val) (‖Wφ ψ m φ 1‖ / 2)
    (half_pos (norm_pos_iff.2 h0))
  refine ⟨φ', h', b, o, fun z => ?_⟩
  have := W_le ψ m (φ := φ - φ') (g := 1) fun u hu => by
    rw [mul_one]; exact (e _ ⟨u, hE hu, rfl⟩).le
  rw [W_sub ψ m (hσ.1.1 h).1 (hσ.1.1 h').1, z, sub_zero] at this
  linarith [norm_pos_iff.2 h0]
theorem pure_fin {W : (v : Pf F S0) → Sp n (Fv F v.1) → ℂ} (h : ∀ᶠ v in cofinite, IsNormalizedSphericalSp (W v))
    (x : FiniteAdelicSymplecticGroup F S0 n) : ∀ᶠ v in cofinite, W v (spMap (finiteAdeleEval v) x) = 1 := by
  filter_upwards [h, eventually_spMap_evf_mem_Kv x] with v h1 h2
  have := congrFun (h1.2 _ h2) 1
  rw [rt, one_mul] at this
  rw [this, h1.1]
open Classical in
theorem pure_split {W : (v : Pf F S0) → Sp n (Fv F v.1) → ℂ} (h : ∀ᶠ v in cofinite, IsNormalizedSphericalSp (W v))
    (x : FiniteAdelicSymplecticGroup F S0 n) (T : Finset (Pf F S0)) : ∏ᶠ v, W v (spMap (finiteAdeleEval v) x) =
      (∏ v ∈ T, W v (spMap (finiteAdeleEval v) x)) * ∏ᶠ v, if v ∈ T then 1 else W v (spMap (finiteAdeleEval v) x) := by
  have hf : (Function.mulSupport fun v => W v (spMap (finiteAdeleEval v) x)).Finite := pure_fin h x
  rw [← finprod_mem_coe_finset, finprod_mem_def, ← finprod_mul_distrib]
  · refine finprod_congr fun v => ?_
    by_cases hv : v ∈ T <;> simp [hv]
  · exact T.finite_toSet.subset fun v hv => by by_contra h; simp at h; simp [h] at hv
  · exact hf.subset fun v hv => by by_cases h : v ∈ T <;> simp [h] at hv ⊢; exact hv
open Classical in
theorem whittakerBounded : WhittakerBoundedObligation := by
  intro F _ _ _ S0 n κ ψ m σ0 _ I hd σ 𝒲 hT hC W hW
  obtain ⟨φ, hφ, ⟨C, hb⟩, ho, h0⟩ := exists_bdd ψ m hd hT.1 hT.2.1
  have hB := hC.2.2 φ hφ ho 1
  set B : FiniteAdelicSymplecticGroup F S0 n → ℂ := fun h => Wφ ψ m φ (1, h) with hBd
  have Bb : ∀ x, ‖B x‖ ≤ C := fun x => W_le ψ m fun _ _ => hb _
  have B1 : B 1 ≠ 0 := h0
  clear_value B
  have loc : ∀ v, ∃ C, ∀ g, ‖W v g‖ ≤ C := fun v => by
    have h1 : ∀ P ∈ Submodule.span ℂ
        {P | ∃ W, IsPureWhittakerTensorSp 𝒲 W ∧ P = fun h : FiniteAdelicSymplecticGroup F S0 n => ∏ᶠ v, W v (spMap (finiteAdeleEval v) h)},
        (fun g => P (finitePlaceEmbeddingSp v g)) ∈ 𝒲 v := fun P hP => by
      induction hP using Submodule.span_induction with
      | mem P hP =>
        obtain ⟨W', hW', rfl⟩ := hP
        convert (𝒲 v).smul_mem (∏ᶠ v', if v' ∈ ({v} : Finset _) then 1 else W' v' 1) (hW'.1 v) using 1
        ext g
        beta_reduce
        rw [pure_split hW'.2 _ {v}, Finset.prod_singleton, eval_finitePlaceEmbeddingSp_self, Pi.smul_apply, smul_eq_mul, mul_comm]
        congr 1
        refine finprod_congr fun v' => ?_
        by_cases h : v' = v
        · simp [h]
        · simp [h, eval_finitePlaceEmbeddingSp_of_ne h]
      | zero => exact zero_mem _
      | add P Q _ _ a b => exact add_mem a b
      | smul c P _ a => exact (𝒲 v).smul_mem c a
    let 𝒲' : Submodule ℂ (Sp n (Fv F v.1) → ℂ) :=
      { carrier := {f | f ∈ 𝒲 v ∧ ∃ C, ∀ g, ‖f g‖ ≤ C}
        zero_mem' := ⟨zero_mem _, 0, by simp⟩
        add_mem' := fun ⟨a, C, h⟩ ⟨a', C', h'⟩ => ⟨add_mem a a', C + C', fun g => norm_add_le_of_le (h g) (h' g)⟩
        smul_mem' := fun c f ⟨a, C, h⟩ => ⟨(𝒲 v).smul_mem c a, ‖c‖ * C, fun g => by
          rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (h g) (norm_nonneg _)⟩ }
    rcases (hC.1 v).1.2.2.2.1 𝒲' (fun f hf => hf.1)
      (fun h f hf => ⟨(hC.1 v).1.1 h f hf.1, hf.2.imp fun C hC g => hC _⟩) with h | h
    · have : (fun g => B (finitePlaceEmbeddingSp v g)) ∈ 𝒲' := ⟨h1 B hB, C, fun g => Bb _⟩
      rw [h, Submodule.mem_bot] at this
      exact absurd (by simpa using congrFun this 1) B1
    · exact (h.ge (hW.1 v)).2
  refine ⟨loc, ?_⟩
  have h2 : ∀ P ∈ Submodule.span ℂ
      {P | ∃ W, IsPureWhittakerTensorSp 𝒲 W ∧ P = fun h : FiniteAdelicSymplecticGroup F S0 n => ∏ᶠ v, W v (spMap (finiteAdeleEval v) h)},
      ∀ᶠ T : Finset (Pf F S0) in atTop, ∀ x : FiniteAdelicSymplecticGroup F S0 n, (∀ v ∈ T, spMap (finiteAdeleEval v) x = 1) →
        P x = P 1 * ∏ᶠ v, if v ∈ T then 1 else W v (spMap (finiteAdeleEval v) x) := fun P hP => by
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨W', hW', rfl⟩ := hP
      filter_upwards [eventually_ge_atTop (Set.Finite.toFinset (hW.2.and hW'.2))] with T hT x hx
      have s : ∀ v ∉ T, IsNormalizedSphericalSp (W v) ∧ IsNormalizedSphericalSp (W' v) := fun v hv => by
        by_contra h; exact hv (hT ((Set.Finite.mem_toFinset _).2 h))
      rw [pure_split hW'.2 x T, pure_split hW'.2 1 T, finprod_eq_one_of_forall_eq_one (f := fun v =>
        if v ∈ T then 1 else W' v (spMap (finiteAdeleEval v) 1)) fun v => by
          by_cases hv : v ∈ T <;> simp [hv, spMap_one]; exact (s v hv).2.1, mul_one]
      congr 1
      · exact Finset.prod_congr rfl fun v hv => by rw [hx v hv, spMap_one]
      · refine finprod_congr fun v => ?_
        by_cases hv : v ∈ T
        · simp [hv]
        · simp [hv, I.sph v _ (hC.1 v) _ (hW.1 v) _ (hW'.1 v) (s v hv).1 (s v hv).2]
    | zero => simp
    | add P Q _ _ a b => filter_upwards [a, b] with T a b x hx; simp [a x hx, b x hx, add_mul]
    | smul c P _ a => filter_upwards [a] with T a x hx; simp [a x hx, mul_assoc]
  obtain ⟨T, hT⟩ := (h2 B hB).exists
  choose c hc using loc
  refine ⟨(∏ v ∈ T, c v) * (C / ‖B 1‖), fun x => ?_⟩
  obtain ⟨y, hy⟩ := exists_finiteAdelicSp_map_eq (fun v => if v ∈ T then 1 else spMap (finiteAdeleEval v) x)
    ((eventually_spMap_evf_mem_Kv x).mono fun v h => by split_ifs; exacts [one_mem _, h])
  have e := hT y fun v hv => by simp [hy, hv]
  rw [pure_split hW.2 x T, norm_mul, norm_prod]
  refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => hc v _) ?_
    (norm_nonneg _) (Finset.prod_nonneg fun v _ => (norm_nonneg _).trans (hc v 1))
  rw [le_div_iff₀ (norm_pos_iff.2 B1), mul_comm, ← norm_mul]
  refine le_of_eq_of_le ?_ (Bb y)
  rw [e]; congr 2
  exact finprod_congr fun v => by by_cases hv : v ∈ T <;> simp [hv, hy]
end SymplecticTransfer.WhittakerL2Bounds
end
end
section
open NumberField MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.WhittakerL2Bounds
open AdelicSymplecticBasics
section abs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
theorem co_cont (σ : URep G) (u u' : σ.E) : Continuous (σ.co u u') := continuous_const.inner (σ.cont u)
theorem co_le (σ : URep G) (u u' : σ.E) (g : G) : ‖σ.co u u' g‖ ≤ ‖u'‖ * ‖u‖ := by
  simpa [URep.co] using norm_inner_le_norm (𝕜 := ℂ) u' (σ.ρ g u)
theorem rho_mul (σ : URep G) (g h : G) (x : σ.E) : σ.ρ (g * h) x = σ.ρ g (σ.ρ h x) := by rw [map_mul]; rfl
theorem sFinite_haarAny : SFinite (haarAny G) := inferInstance
theorem inner_inv (σ : URep G) (g : G) (a b : σ.E) : inner ℂ (σ.ρ g⁻¹ a) b = inner ℂ a (σ.ρ g b) := by
  rw [← (σ.ρ g).inner_map_map, ← rho_mul]; simp
theorem co_inv (σ : URep G) (u u' : σ.E) (g : G) : σ.co u u' g⁻¹ = starRingEnd ℂ (σ.co u' u g) := by
  rw [URep.co, URep.co, ← inner_conj_symm, inner_inv]
theorem co_L2 (σ : URep G) (u u' : σ.E) {μ : Measure G} (h : Integrable (σ.co u u') μ) :
    MemLp (σ.co u u') 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm h.1]
  refine (h.norm.const_mul (‖u'‖ * ‖u‖)).mono' ((co_cont σ u u').norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (co_le σ u u' g) (norm_nonneg _)
theorem int_conj {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ} (h : Integrable f μ) :
    Integrable (fun x => starRingEnd ℂ (f x)) μ := Complex.conjCLE.toContinuousLinearMap.integrable_comp h
theorem int_shift {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {ν : Measure G}
    [ν.IsHaarMeasure] {a : X → ℂ} (ha : Integrable a μ) {M : G → ℂ} (Mc : Continuous M)
    (Mi : Integrable M ν) {s : X → G} (hs : Measurable s) {b : G → ℂ} (bc : Continuous b) {C : ℝ}
    (hC : ∀ y, ‖b y‖ ≤ C) :
    Integrable (Function.uncurry fun x y => a x * (M (s x * y) * b y)) (μ.prod ν) := by
  have hm : AEStronglyMeasurable (Function.uncurry fun x y => a x * (M (s x * y) * b y)) (μ.prod ν) :=
    ha.1.comp_fst.mul ((Mc.measurable.comp ((hs.comp measurable_fst).mul measurable_snd)).mul
      (bc.measurable.comp measurable_snd)).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm.enorm]
  refine lt_of_le_of_lt (lintegral_mono (g := fun x => ‖a x‖ₑ * ((∫⁻ y, ‖M y‖ₑ ∂ν) * ENNReal.ofReal C))
    fun x => ?_) ?_
  · simp only [Function.uncurry, enorm_mul]
    rw [lintegral_const_mul' _ _ enorm_ne_top, ← lintegral_mul_left_eq_self (fun y => ‖M y‖ₑ) (s x),
      ← lintegral_mul_const' _ _ (by simp)]
    refine mul_le_mul_right (lintegral_mono fun y => mul_le_mul_right ?_ _) _
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC y)
  · rw [lintegral_mul_const'' _ ha.1.enorm]
    exact ENNReal.mul_lt_top ha.2 (ENNReal.mul_lt_top Mi.2 (by simp))
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {R : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [LocallyCompactSpace R]
  [T2Space R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
theorem integral_pairing_mul_right_swap (hD : IsFundamentalDomain Γ D μ) {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {a : X → ℂ} (ha : Integrable a ν) {j : X → H} (hj : Measurable j) {φ φ' : H → ℂ} (hc : Continuous φ)
    (hf : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) (h2 : MemLp φ 2 (μ.restrict D)) (h2' : MemLp φ' 2 (μ.restrict D)) :
    ∫ y in D, (∫ x, a x * φ (y * j x) ∂ν) * starRingEnd ℂ (φ' y) ∂μ =
      ∫ x, a x * ∫ y in D, φ (y * j x) * starRingEnd ℂ (φ' y) ∂μ ∂ν :=
  pair ha (measurable_uncurry_mul_right hj hc) h2.ne (fun x _ => (eLpNorm_mul_right_restrict hD hf (j x)).le) h2'.star
theorem contains_abs (hO : InSchurOrth) (hD : IsFundamentalDomain Γ D μ) (hfin : μ D < ⊤)
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant] (ν : Measure R) [ν.IsHaarMeasure]
    (i : R →* H) (ic : Continuous i) (j : G →* R) (jc : Continuous j) (π : R →* G) (hπ : ∀ z, π (j z) = z)
    (σ : URep G) (u u' : σ.E) (hi : Integrable (σ.co u' u') μG) {M M' : R → ℂ} (Mc : Continuous M)
    (Mi : Integrable M ν) (hM : ∀ y, M y = starRingEnd ℂ (σ.co u u' (π y)) * M' y)
    (hM' : ∀ z y, M' (j z * y) = M' y) {φ : H → ℂ} (hc : Continuous φ)
    (hf : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) (hb : ∃ C, ∀ g, ‖φ g‖ ≤ C) (h0 : conv ν i M φ ≠ 0) :
    ∃ u₀ : σ.E, u₀ ≠ 0 ∧ ∀ g, ∫ x in D, conv ν i M φ (x * i (j g)) * starRingEnd ℂ (conv ν i M φ x) ∂μ =
      σ.co u₀ u₀ g := by
  have := haar_inv_of_right μG
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hfin⟩
  have u0 : u' ≠ 0 := by
    rintro rfl
    exact h0 (funext fun g => by simp [conv, hM, URep.co])
  obtain ⟨d, dp, hd⟩ := (hO G μG inferInstance inferInstance σ).1 ⟨u', u0, co_L2 σ _ _ hi⟩
  have mi := int_conj hi
  have pc := conv_cont (ν := ν) ic.measurable Mi hc (LocallyBoundedOnSupport.of_bdd hb)
  have pi : ∀ γ ∈ Γ, ∀ g, conv ν i M φ (γ * g) = conv ν i M φ g := fun γ h => conv_inv (hf γ h)
  obtain ⟨C', hC'⟩ := conv_bdd (j := i) Mi hb
  obtain ⟨C, hC⟩ := hb
  have b : ∀ g h, ∫ x, starRingEnd ℂ (σ.co u' u' x) * conv ν i M φ (h * i (j (x * g))) ∂μG =
      (d : ℂ)⁻¹ * σ.co u' u' g * conv ν i M φ h := fun g h => by
    have e : ∀ z, conv ν i M φ (h * i (j z)) = ∫ y, M ((j z)⁻¹ * y) * φ (h * i y) ∂ν := fun z => by
      rw [← integral_mul_left_eq_self _ (j z)]; simp [conv, mul_assoc]
    simp only [e, ← integral_const_mul]
    rw [integral_integral_swap (int_shift mi Mc Mi (s := fun x => (j (x * g))⁻¹) (by fun_prop)
      (b := fun y => φ (h * i y)) (by fun_prop) fun y => hC _), conv, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have e2 : ∀ x, starRingEnd ℂ (σ.co u' u' x) * (M ((j (x * g))⁻¹ * y) * φ (h * i y)) =
        (σ.co (σ.ρ g u') (σ.ρ (π y) u) x * starRingEnd ℂ (σ.co u' u' x)) * (M' y * φ (h * i y)) := fun x => by
      rw [hM, ← map_inv, hM', map_mul, hπ]
      simp only [URep.co, inner_conj_symm, rho_mul, inner_inv]
      ring
    simp only [e2]
    rw [integral_mul_const, (hd _ _ _ _).2, hM]
    simp only [URep.co, inner_conj_symm]
    ring
  set φ' := conv ν i M φ with hφ'
  have p2 : MemLp φ' 2 (μ.restrict D) := MemLp.of_bound pc.aestronglyMeasurable C' (Eventually.of_forall hC')
  set c : G → ℂ := fun g => ∫ x in D, φ' (x * i (j g)) * starRingEnd ℂ (φ' x) ∂μ with hcd
  have c1 : ∀ g, ∫ x, starRingEnd ℂ (σ.co u' u' x) * c (x * g) ∂μG = (d : ℂ)⁻¹ * σ.co u' u' g * c 1 := fun g => by
    rw [← integral_pairing_mul_right_swap hD mi (j := fun x => i (j (x * g))) (by fun_prop) pc pi p2 p2]
    simp only [b, hcd, mul_assoc, integral_const_mul, map_one, mul_one]
  have c2 : ∀ g, ∫ x, starRingEnd ℂ (σ.co u' u' x) * c (g * x) ∂μG = (d : ℂ)⁻¹ * σ.co u' u' 1 * c g := fun g => by
    rw [← integral_pairing_mul_right_swap hD mi (j := fun x => i (j (g * x))) (by fun_prop) pc pi p2 p2]
    have := fun y => b 1 (y * i (j g))
    simp only [mul_one, mul_assoc] at this
    simp only [this, hcd, mul_assoc, integral_const_mul, map_mul]
  have c3 : ∀ z, c z⁻¹ = starRingEnd ℂ (c z) := fun z => by
    simp only [hcd]
    rw [← integral_conj, ← setIntegral_fundamentalDomain_mul_right hD (f := fun x => φ' (x * i (j z⁻¹)) * starRingEnd ℂ (φ' x))
      (fun γ h g => by simp only [mul_assoc, pi γ h]) (i (j z))]
    simp [mul_assoc, mul_comm]
  have n1 : σ.co u' u' 1 = ((‖u'‖ ^ 2 : ℝ) : ℂ) := by simp [URep.co, inner_self_eq_norm_sq_to_K]
  have c4 : ∀ g, σ.co u' u' g * c 1 = ((‖u'‖ ^ 2 : ℝ) : ℂ) * c g := fun g => by
    have := c1 g
    rw [← integral_inv_eq_self] at this
    have e : ∀ x, starRingEnd ℂ (σ.co u' u' x⁻¹) * c (x⁻¹ * g) =
        starRingEnd ℂ (starRingEnd ℂ (σ.co u' u' x) * c (g⁻¹ * x)) := fun x => by
      rw [map_mul, ← c3, co_inv]; simp
    simp only [e] at this
    rw [integral_conj, c2, c3, n1] at this
    have d0 : (d : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast dp.ne')
    apply mul_left_cancel₀ d0
    rw [← mul_assoc, ← this]; simp [mul_assoc]
  have r1 : c 1 = ((∫ x in D, ‖φ' x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    simp only [hcd, map_one, mul_one, Complex.mul_conj']
    rw [← integral_complex_ofReal]; simp
  set r := ∫ x in D, ‖φ' x‖ ^ 2 ∂μ with hr
  have r0 : 0 ≤ r := integral_nonneg fun _ => sq_nonneg _
  have rp : r ≠ 0 := fun h => h0 (zero_of_norm hD pc pi (by
    rw [hr, integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      ((memLp_two_iff_integrable_sq_norm p2.aestronglyMeasurable).1 p2)] at h
    refine (lintegral_eq_zero_iff (pc.measurable.enorm.pow_const 2)).2 (h.mono fun x hx => ?_)
    simpa using hx))
  have nu : ‖u'‖ ≠ 0 := norm_ne_zero_iff.2 u0
  refine ⟨((√r / ‖u'‖ : ℝ) : ℂ) • u', smul_ne_zero (by
    exact_mod_cast div_ne_zero (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne r0 rp.symm)) nu) u0, fun g => ?_⟩
  show c g = _
  have nu' : ((‖u'‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 nu
  apply mul_left_cancel₀ nu'
  rw [← c4, r1]
  simp only [URep.co, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have : ((r : ℝ) : ℂ) = ((‖u'‖ ^ 2 * (√r / ‖u'‖) * (√r / ‖u'‖) : ℝ) : ℂ) := by
    congr 1; field_simp; rw [Real.sq_sqrt r0]
  rw [this]; push_cast; ring
end abs
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
theorem co_re_int (hX : InXi n) (hn : 1 ≤ n) (hκ : (n : ℝ) < κ) (σ0 : Sigma0 F S0 n κ) (w) {u u'}
    (hu : (σ0.re w).IsKFiniteVector (Kre n) u) (hu' : (σ0.re w).IsKFiniteVector (Kre n) u') (μ : Measure (Sp n ℝ))
    [μ.IsHaarMeasure] : Integrable ((σ0.re w).co u u') μ := by
  obtain ⟨C, hC⟩ := σ0.decay w u u' hu hu'
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have := hX.2.2.1 μ inferInstance (κ - 1) (by linarith)
  rw [show 2 + (κ - 1) = 1 + κ by ring] at this
  exact (this.const_mul C).mono' (co_cont _ _ _).aestronglyMeasurable (Eventually.of_forall hC)
theorem continuous_testVec_matrixCoefficient {σ0 : Sigma0 F S0 n κ} (t : TestVec σ0) : Continuous t.mR :=
  Complex.continuous_conj.comp ((continuous_finsetProd _ fun w _ => (co_cont _ _ _).comp (by fun_prop)).mul
    (continuous_finsetProd _ fun v _ => (co_cont _ _ _).comp (by fun_prop)))
open Classical in
theorem testOperatorCusp : TestOperatorCuspObligation := by
  intro F _ _ _ S0 n κ ψ m σ0 hn I _ h1 hκ t σ hσ φ hφ hb
  have := m.haar
  have := I.meas.1
  have := sFinite_haarAny (G := SAdicSymplecticGroup F S0 n)
  have Mi := (h1 hκ t).2.2.2.1
  have c2 := hσ.1.1 hφ
  have ic : Continuous (MonoidHom.inl (SAdicSymplecticGroup F S0 n) (FiniteAdelicSymplecticGroup F S0 n)) := continuous_id.prodMk continuous_const
  have hm : t.app φ ∈ σ := conv_mem m.fd ic.measurable Mi (LocallyBoundedOnSupport.of_bdd hb) hσ.1 hφ
  refine ⟨hm, fun h0 => ⟨fun w => ⟨_, hm, ?_⟩, fun v => ⟨_, hm, ?_⟩⟩⟩
  · have := I.meas.2.2.2.1 (haarAny _) inferInstance
    refine contains_abs I.orth m.fd I.meas.2.2.1 (haarAny _) (haarAny _) _ ic
      ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => Sp n ℝ) w))
      ((continuous_mulSingle (A := fun _ => Sp n ℝ) w).prodMk continuous_const)
      ((Pi.evalMonoidHom (fun _ => Sp n ℝ) w).comp (MonoidHom.fst _ _)) (fun z => by simp)
      (σ0.re w) (t.u w) (t.u' w) (co_re_int I.xi hn hκ σ0 w (t.hu w).2 (t.hu w).2 _) (continuous_testVec_matrixCoefficient t) Mi
      (M' := fun g => starRingEnd ℂ ((∏ w' ∈ Finset.univ.erase w, (σ0.re w').co (t.u w') (t.u' w') (g.1 w')) *
        ∏ v, (σ0.fin v).co (t.x v) (t.x' v) (g.2 v))) (fun y => ?_) (fun z y => ?_) c2.1 c2.2.1 hb h0
    · rw [TestVec.mR, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w), mul_assoc, map_mul]; rfl
    · congr 2
      · refine Finset.prod_congr rfl fun w' hw => ?_
        simp [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hw)]
      · simp
  · have := I.meas.2.2.2.2.1 v.1 (haarAny _) inferInstance
    refine contains_abs I.orth m.fd I.meas.2.2.1 (haarAny _) (haarAny _) _ ic
      ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun v : S0 => Sp n (Fv F v.1)) v))
      (continuous_const.prodMk (continuous_mulSingle (A := fun v : S0 => Sp n (Fv F v.1)) v))
      ((Pi.evalMonoidHom (fun v : S0 => Sp n (Fv F v.1)) v).comp (MonoidHom.snd _ _)) (fun z => by simp)
      (σ0.fin v) (t.x v) (t.x' v) ((co_cont _ _ _).integrable_of_hasCompactSupport
        (σ0.sc v _ _ (t.hx v).2 (t.hx v).2)) (continuous_testVec_matrixCoefficient t) Mi
      (M' := fun g => starRingEnd ℂ ((∏ w, (σ0.re w).co (t.u w) (t.u' w) (g.1 w)) *
        ∏ v' ∈ Finset.univ.erase v, (σ0.fin v').co (t.x v') (t.x' v') (g.2 v')))
      (fun y => ?_) (fun z y => ?_) c2.1 c2.2.1 hb h0
    · rw [TestVec.mR, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), mul_left_comm, map_mul]; rfl
    · congr 2
      · simp
      · refine Finset.prod_congr rfl fun w' hw => ?_
        simp [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hw)]
end SymplecticTransfer.WhittakerL2Bounds
end
end
section
open NumberField MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.WhittakerL2Bounds
open AdelicSymplecticBasics
section abs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
def wl (σ : URep G) {N : Subgroup G} (ν : Measure N) (χ : N → ℂ) (u u' : σ.E) (x : G) : ℂ :=
  ∫ a : N, starRingEnd ℂ (σ.co u u' (a.1 * x)) * χ a ∂ν
theorem continuous_conj_matrixCoefficient (σ : URep G) (u u' : σ.E) : Continuous fun x => starRingEnd ℂ (σ.co u u' x) :=
  Complex.continuous_conj.comp (co_cont σ u u')
variable (hB : InBruhat) (μ : Measure G) [μ.IsHaarMeasure] {N : Subgroup G} (hN : IsClosed (N : Set G))
  (ν : Measure N) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] (σ : URep G) (χ : N → ℂ)
include hB hN in
theorem zero_of_w {u u' : σ.E} (h : ∀ x, wl σ ν χ u u' x = 0) {f : G → ℂ} (fc : Continuous f)
    (fe : ∀ (a : N) x, f (a.1 * x) = χ a * f x)
    (hi : Integrable (fun x => starRingEnd ℂ (σ.co u u' x) * f x) μ) :
    ∫ x, starRingEnd ℂ (σ.co u u' x) * f x ∂μ = 0 := by
  refine bruhat hB μ hN ν ((continuous_conj_matrixCoefficient σ u u').mul fc) hi fun x => ?_
  simp only [fe, ← mul_assoc, integral_mul_const]
  rw [show ∫ a : N, starRingEnd ℂ (σ.co u u' (a.1 * x)) * χ a ∂ν = 0 from h x, zero_mul]
include hB hN in
theorem w_fin (hO : InSchurOrth) [μ.IsMulRightInvariant] (lam : σ.E →ₗ[ℂ] ℂ) {u : σ.E}
    (hu : IsOpen {g | σ.ρ g u = u}) (h0 : lam u ≠ 0) (hs : HasCompactSupport (σ.co u u))
    (he : ∀ (a : N) y, IsOpen {g | σ.ρ g y = y} → lam (σ.ρ a.1 y) = χ a * lam y) :
    ∃ x, wl σ ν χ u u x ≠ 0 := by
  by_contra! h
  have u0 : u ≠ 0 := by rintro rfl; simp at h0
  have sm : FSmooth fun g => σ.ρ g u := smooth_of_eventually_rightTranslate_eq (by
    filter_upwards [hu.mem_nhds (show σ.ρ 1 u = u by simp)] with j hj
    ext g; simp only [rt, rho_mul]; rw [hj])
  have lc := sm.isLocallyConstant
  have fc : Continuous fun g => lam (σ.ρ g u) := (lc.comp lam).continuous
  have cs : HasCompactSupport fun x => starRingEnd ℂ (σ.co u u x) := hs.comp_left (map_zero _)
  have z := zero_of_w hB μ hN ν σ χ h fc (fun a x => by
    rw [rho_mul]
    refine he a _ ?_
    have : {g | σ.ρ g (σ.ρ x u) = σ.ρ x u} = (fun g => x⁻¹ * g * x) ⁻¹' {g | σ.ρ g u = u} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, rho_mul]
      rw [← (σ.ρ x).injective.eq_iff (a := σ.ρ x⁻¹ _), ← rho_mul σ x x⁻¹]; simp
    rw [this]; exact hu.preimage (by fun_prop))
    (((continuous_conj_matrixCoefficient σ u u).mul fc).integrable_of_hasCompactSupport cs.mul_right)
  have hK : IsCompact (insert 1 (tsupport (σ.co u u))) := hs.isCompact.insert 1
  have := isCompact_iff_compactSpace.1 hK
  have fin := (lc.comp_continuous (continuous_subtype_val (p := (· ∈ insert 1 (tsupport (σ.co u u)))))).range_finite
  have := FiniteDimensional.span_of_finite ℂ fin
  obtain ⟨L, hL, -⟩ := exists_extension_norm_eq _ (LinearMap.toContinuousLinearMap (lam.domRestrict
    (Submodule.span ℂ (Set.range ((fun g => σ.ρ g u) ∘ (Subtype.val : ↥(insert 1 (tsupport (σ.co u u))) → G))))))
  have hL' : ∀ g ∈ insert 1 (tsupport (σ.co u u)), L (σ.ρ g u) = lam (σ.ρ g u) := fun g hg =>
    hL ⟨_, Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩⟩
  obtain ⟨d, dp, hd⟩ := (hO G μ inferInstance inferInstance σ).1
    ⟨u, u0, co_L2 σ _ _ ((co_cont σ u u).integrable_of_hasCompactSupport hs)⟩
  have i : Integrable (fun x => starRingEnd ℂ (σ.co u u x) • σ.ρ x u) μ :=
    ((continuous_conj_matrixCoefficient σ u u).smul (σ.cont u)).integrable_of_hasCompactSupport cs.smul_right
  have e : ∫ x, starRingEnd ℂ (σ.co u u x) • σ.ρ x u ∂μ = ((d : ℂ)⁻¹ * inner ℂ u u) • u := by
    refine ext_inner_left ℂ fun y => ?_
    rw [← integral_inner i, inner_smul_right, ← (hd u u u y).2]
    simp only [inner_smul_right, URep.co, mul_comm]
  have e2 := L.integral_comp_comm i
  rw [e, map_smul, show L u = lam u by simpa using hL' 1 (Set.mem_insert _ _)] at e2
  have e3 : ∀ x, L (starRingEnd ℂ (σ.co u u x) • σ.ρ x u) = starRingEnd ℂ (σ.co u u x) * lam (σ.ρ x u) :=
    fun x => by
      by_cases hx : σ.co u u x = 0
      · simp [hx]
      · rw [map_smul, hL' x (Set.mem_insert_of_mem _ (subset_tsupport _ hx)), smul_eq_mul]
  simp only [e3, z] at e2
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero (by exact_mod_cast dp.ne')) (inner_self_ne_zero.2 u0)) h0 e2.symm
theorem eq_zero_of_integral_separatesPoints_mul_eq_zero {A : Subalgebra ℝ C(G, ℝ)} (hA : A.SeparatesPoints) {c h : G → ℝ} (cc : Continuous c)
    (cs : HasCompactSupport c) (c0 : ∀ x, 0 ≤ c x) (hc : Continuous h)
    (hz : ∀ p ∈ A, ∫ x, p x * c x * h x ∂μ = 0) {y : G} (hy : c y ≠ 0) : h y = 0 := by
  by_contra hn
  have i : ∀ p : G → ℝ, Continuous p → Integrable (fun x => p x * c x * h x) μ := fun p pc =>
    ((pc.mul cc).mul hc).integrable_of_hasCompactSupport cs.mul_left.mul_right
  have pos : 0 < ∫ x, h x * c x * h x ∂μ :=
    ((hc.mul cc).mul hc).integral_pos_of_hasCompactSupport_nonneg_nonzero cs.mul_left.mul_right
      (fun x => by have := mul_nonneg (mul_self_nonneg (h x)) (c0 x); simp only [Pi.zero_apply]; linarith)
      (x := y) (mul_ne_zero (mul_ne_zero hn hy) hn)
  have i1 := (i (fun _ => 1) continuous_const).norm
  set B := ∫ x, ‖1 * c x * h x‖ ∂μ with hB
  have B0 : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  set r := ∫ x, h x * c x * h x ∂μ with hr
  obtain ⟨p, hp, e⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints hA
    ⟨h, hc⟩ cs.isCompact (ε := r / (B + 1)) (by positivity)
  have : r ≤ r / (B + 1) * B := by
    calc r = ∫ x, h x * c x * h x - p x * c x * h x ∂μ := by
          rw [integral_sub (i h hc) (i p p.continuous), hz p hp, sub_zero]
      _ ≤ ∫ x, r / (B + 1) * ‖1 * c x * h x‖ ∂μ := by
          refine integral_mono ((i h hc).sub (i p p.continuous)) (i1.const_mul _) fun x => ?_
          by_cases hx : c x = 0
          · simp [hx]
          · have := (e x (subset_tsupport _ hx)).le
            rw [norm_sub_rev] at this
            calc _ = (h x - p x) * (1 * c x * h x) := by ring
              _ ≤ _ := (le_abs_self _).trans (by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right this (abs_nonneg _))
      _ = _ := integral_const_mul _ _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
  nlinarith
def lt (k : G) (p : C(G, ℝ)) : C(G, ℝ) := p.comp ⟨(k * ·), continuous_const_mul k⟩
def leftFiniteFunctions (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Subalgebra ℝ C(G, ℝ) where
  carrier := {p | ∃ V : Submodule ℝ C(G, ℝ), V.FG ∧ ∀ k, lt k p ∈ V}
  mul_mem' := fun ⟨V, h, e⟩ ⟨W, h', e'⟩ => ⟨V * W, h.mul h', fun k => Submodule.mul_mem_mul (e k) (e' k)⟩
  add_mem' := fun ⟨V, h, e⟩ ⟨W, h', e'⟩ => ⟨V ⊔ W, h.sup h', fun k => Submodule.add_mem_sup (e k) (e' k)⟩
  algebraMap_mem' r := ⟨Submodule.span ℝ {algebraMap ℝ _ r}, Submodule.fg_span_singleton _,
    fun _ => Submodule.mem_span_singleton_self _⟩
theorem kFinite_integral_smul (K : Set G) {c : G → ℝ} (cc : Continuous c) (cs : HasCompactSupport c)
    (cK : ∀ k ∈ K, ∀ x, c (k * x) = c x) {p : C(G, ℝ)} (hp : p ∈ leftFiniteFunctions G) (u : σ.E) :
    σ.IsKFiniteVector K (∫ y, ((p y * c y : ℝ) : ℂ) • σ.ρ y u ∂μ) := by
  obtain ⟨V, ⟨s, hs⟩, hV⟩ := hp
  let A : C(G, ℝ) → σ.E := fun p => ∫ y, ((p y * c y : ℝ) : ℂ) • σ.ρ y u ∂μ
  have i : ∀ p : C(G, ℝ), Integrable (fun y => ((p y * c y : ℝ) : ℂ) • σ.ρ y u) μ := fun p =>
    ((Complex.continuous_ofReal.comp (p.continuous.mul cc)).smul (σ.cont u)).integrable_of_hasCompactSupport
      ((cs.mul_left (f := p)).comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)).smul_right
  have h : ∀ q ∈ Submodule.span ℝ (s : Set C(G, ℝ)), A q ∈ Submodule.span ℂ (A '' s) := fun q hq => by
    induction hq using Submodule.span_induction with
    | mem q hq => exact Submodule.subset_span ⟨q, hq, rfl⟩
    | zero => simp [A]
    | add p q _ _ a b =>
      convert add_mem a b
      simp only [A]; rw [← integral_add (i p) (i q)]; simp [add_mul, add_smul]
    | smul r p _ a =>
      convert Submodule.smul_mem _ (r : ℂ) a
      simp only [A]; rw [← integral_smul]; simp [mul_smul, mul_assoc]
  have := FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image A)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (A '' s)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  refine Set.mem_of_eq_of_mem ?_ (h (lt k⁻¹ p) (hs ▸ hV _))
  have := (σ.ρ k).toLinearIsometry.integral_comp_comm (μ := μ) fun y => ((p y * c y : ℝ) : ℂ) • σ.ρ y u
  refine this.symm.trans ?_
  simp only [A]
  rw [← integral_mul_left_eq_self (fun y => ((lt k⁻¹ p y * c y : ℝ) : ℂ) • σ.ρ y u) k]
  simp [lt, cK k hk, rho_mul]
include hB hN in
theorem w_re (K : Set G) (hA : (leftFiniteFunctions G).SeparatesPoints) (hc : ∀ y, ∃ c : G → ℝ, Continuous c ∧
      HasCompactSupport c ∧ (∀ x, 0 ≤ c x) ∧ c y ≠ 0 ∧ ∀ k ∈ K, ∀ x, c (k * x) = c x) {u u' : σ.E}
    (hi : ∀ u', σ.IsKFiniteVector K u' → Integrable (σ.co u u') μ) (h : ∀ u', σ.IsKFiniteVector K u' → ∀ x, wl σ ν χ u u' x = 0)
    (hu' : σ.IsKFiniteVector K u') {f : G → ℂ} (fc : Continuous f) (fb : ∃ C, ∀ x, ‖f x‖ ≤ C)
    (fe : ∀ (a : N) x, f (a.1 * x) = χ a * f x) (y : G) :
    ∫ x, starRingEnd ℂ (σ.co u u' x) * f (y * x) ∂μ = 0 := by
  obtain ⟨c, cc, cs, c0, cy, cK⟩ := hc y
  have mi := int_conj (hi u' hu')
  have Tc := conv_cont measurable_id mi fc (LocallyBoundedOnSupport.of_bdd fb)
  obtain ⟨C, hC⟩ := fb
  show conv μ id (fun x => starRingEnd ℂ (σ.co u u' x)) f y = 0
  set T := conv μ id (fun x => starRingEnd ℂ (σ.co u u' x)) f with hT
  have ac : ∀ p : C(G, ℝ), Continuous fun y => ((p y * c y : ℝ) : ℂ) := fun p =>
    Complex.continuous_ofReal.comp (p.continuous.mul cc)
  have as : ∀ p : C(G, ℝ), HasCompactSupport fun y => ((p y * c y : ℝ) : ℂ) := fun p =>
    (cs.mul_left (f := p)).comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  have key : ∀ p ∈ leftFiniteFunctions G, ∫ y, ((p y * c y : ℝ) : ℂ) * T y ∂μ = 0 := fun p hp => by
    have kf := kFinite_integral_smul μ σ K cc cs cK hp u'
    have z := zero_of_w hB μ hN ν σ χ (h _ kf) fc fe
      ((int_conj (hi _ kf)).mul_bdd fc.aestronglyMeasurable (Eventually.of_forall hC))
    have e : ∀ y, T y = ∫ x, starRingEnd ℂ (σ.co u u' (y⁻¹ * x)) * f x ∂μ := fun y => by
      rw [← integral_mul_left_eq_self _ y]; simp [hT, conv]
    simp only [e, ← integral_const_mul]
    rw [integral_integral_swap (int_shift ((ac p).integrable_of_hasCompactSupport (as p)) (continuous_conj_matrixCoefficient σ u u') mi
      (s := fun y => y⁻¹) measurable_inv fc hC), ← z]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [← mul_assoc, integral_mul_const, URep.co, inner_conj_symm, rho_mul, inner_inv]
    rw [← integral_inner (f := fun y => ((p y * c y : ℝ) : ℂ) • σ.ρ y u') (((ac p).smul (σ.cont u')).integrable_of_hasCompactSupport (as p).smul_right)]
    simp only [inner_smul_right]
  have part : ∀ l : ℂ →L[ℝ] ℝ, l (T y) = 0 := fun l => by
    refine eq_zero_of_integral_separatesPoints_mul_eq_zero μ hA cc cs c0 (l.continuous.comp Tc) (fun p hp => ?_) cy
    have := l.integral_comp_comm (((ac p).mul Tc).integrable_of_hasCompactSupport (μ := μ) (as p).mul_right)
    simp only [Pi.mul_apply] at this
    rw [key p hp, map_zero] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Function.comp]
    rw [← Complex.real_smul, map_smul, smul_eq_mul]
  exact Complex.ext (part Complex.reCLM) (part Complex.imCLM)
end abs
variable {n : ℕ}
theorem sep_re : (leftFiniteFunctions (Sp n ℝ)).SeparatesPoints := fun x y hxy => by
  obtain ⟨i, j, h⟩ : ∃ i j, x.val i j ≠ y.val i j := by
    by_contra! h; exact hxy (Subtype.ext (Matrix.ext h))
  let e : _ → C(Sp n ℝ, ℝ) := fun i => ⟨fun g => g.val i j, continuous_symplectic_entry i j⟩
  refine ⟨_, ⟨e i, ⟨Submodule.span ℝ (Set.range e), Submodule.fg_span (Set.finite_range e), fun k => ?_⟩, rfl⟩, h⟩
  have : lt k (e i) = ∑ l, k.val i l • e l := by
    ext g; simp [lt, e, Matrix.mul_apply]
  rw [this]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
theorem cut_re (y : Sp n ℝ) : ∃ c : Sp n ℝ → ℝ, Continuous c ∧ HasCompactSupport c ∧ (∀ x, 0 ≤ c x) ∧
    c y ≠ 0 ∧ ∀ k ∈ (Kre n : Set (Sp n ℝ)), ∀ x, c (k * x) = c x := by
  let Q : Sp n ℝ → ℝ := fun g => (g.val.transpose * g.val).trace
  have Qc : Continuous Q := (continuous_subtype_val.matrix_transpose.matrix_mul continuous_subtype_val).matrix_trace
  have Qe : ∀ g i j, g.val i j * g.val i j ≤ Q g := fun g i j => by
    simp only [Q, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact (Finset.single_le_sum (f := fun l => g.val l j * g.val l j) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun j => ∑ l, g.val l j * g.val l j)
      (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ j))
  refine ⟨fun g => max 0 (Q y + 1 - Q g), by fun_prop, ?_, fun _ => le_max_left _ _, by simp, fun k hk x => ?_⟩
  · have hK := (isClosedEmbedding_symplectic_val (n := n) (A := ℝ)).isCompact_preimage (isCompact_univ_pi fun _ =>
      isCompact_univ_pi fun _ => isCompact_Icc (a := -(Q y + 2)) (b := Q y + 2))
    refine HasCompactSupport.intro hK fun g hg => max_eq_left ?_
    by_contra! h
    refine hg fun i _ j _ => ?_
    have := Qe g i j
    constructor <;> nlinarith [mul_self_nonneg (g.val i j + 1), mul_self_nonneg (g.val i j - 1)]
  · have h1 : k.val.transpose * k.val = 1 := mul_eq_one_comm.1 (mem_Kre.1 hk)
    have : Q (k * x) = Q x := by
      simp only [Q, Submonoid.coe_mul, Matrix.transpose_mul]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc k.val.transpose, h1, Matrix.one_mul]
    simp only [this]
end SymplecticTransfer.WhittakerL2Bounds
end
end
section
open NumberField MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.WhittakerL2Bounds
open AdelicSymplecticBasics
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
theorem approx_id (hD : IsFundamentalDomain Γ D μ) {φ : H → ℂ} (hc : Continuous φ)
    (hf : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) (h2 : MemLp φ 2 (μ.restrict D)) {Ω : Set H} (hΩ : IsCompact Ω)
    {ε : ℝ} (hε : 0 < ε) : ∃ V ∈ 𝓝 (1 : H), ∀ a : H → ℝ, Continuous a → HasCompactSupport a →
      (∀ x, 0 ≤ a x) → a 1 ≠ 0 → (∀ x, a x ≠ 0 → x ∈ V) → ∃ c : ℂ,
      eLpNorm (φ - c • conv μ id (fun x => (a x : ℂ)) φ) 2 (μ.restrict D) ≤ ENNReal.ofReal ε ∧
      ∀ g ∈ Ω, ‖φ g - (c • conv μ id (fun x => (a x : ℂ)) φ) g‖ ≤ ε := by
  have h1 := eventually_eLpNorm_sub_mul_right_le hD hc hf h2 (ENNReal.ofReal ε) (by simpa using hε)
  have h3 : ∀ᶠ y in 𝓝 (1 : H), ∀ g ∈ Ω, ‖φ g - φ (g * y)‖ ≤ ε := by
    refine hΩ.eventually_forall_of_forall_eventually fun g _ => ?_
    have : Continuous fun z : H × H => ‖φ z.2 - φ (z.2 * z.1)‖ := by fun_prop
    exact ((this.tendsto (1, g)).eventually (gt_mem_nhds (by simpa using hε))).mono fun _ h => h.le
  refine ⟨_, h1.and h3, fun a ac as a0 a1 hV => ?_⟩
  have ai : Integrable a μ := ac.integrable_of_hasCompactSupport as
  have cp : 0 < ∫ x, a x ∂μ := ac.integral_pos_of_hasCompactSupport_nonneg_nonzero as a0 a1
  set c := ∫ x, a x ∂μ with hcd
  have aC : Continuous fun x => (a x : ℂ) := Complex.continuous_ofReal.comp ac
  have sC : HasCompactSupport fun x => (a x : ℂ) := as.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  have bi : Integrable (fun x => c⁻¹ * a x) μ := ai.const_mul _
  have b0 : ∀ x, 0 ≤ c⁻¹ * a x := fun x => mul_nonneg (inv_pos.2 cp).le (a0 x)
  have b1 : ∫ x, c⁻¹ * a x ∂μ = 1 := by rw [integral_const_mul, inv_mul_cancel₀ cp.ne']
  have bV : ∀ x, ((c⁻¹ * a x : ℝ) : ℂ) ≠ 0 → a x ≠ 0 := fun x h e => h (by simp [e])
  have e : φ - ((c⁻¹ : ℝ) : ℂ) • conv μ id (fun x => (a x : ℂ)) φ =
      fun g => ∫ x, ((c⁻¹ * a x : ℝ) : ℂ) * (φ g - φ (g * x)) ∂μ := by
    ext g
    have i := (conv_int measurable_id ai.ofReal hc (LocallyBoundedOnSupport.of_cpt sC hc) g).const_mul ((c⁻¹ : ℝ) : ℂ)
    simp only [mul_sub]
    rw [integral_sub (bi.ofReal.mul_const _) (by simpa [mul_assoc] using i), integral_mul_const,
      integral_complex_ofReal, b1]
    simp [conv, mul_assoc, integral_const_mul]
  refine ⟨(c⁻¹ : ℝ), ?_, fun g hg => ?_⟩
  · rw [e]
    refine (cs (F := fun x g => φ g - φ (g * x)) bi.ofReal.1 ((hc.measurable.comp measurable_snd).sub
      (measurable_uncurry_mul_right measurable_id hc)) fun x hx => (hV x (bV x hx)).1).trans (le_of_eq ?_)
    have : ∫⁻ x, ‖((c⁻¹ * a x : ℝ) : ℂ)‖ₑ ∂μ = 1 := by
      rw [← ENNReal.ofReal_one, ← b1, ofReal_integral_eq_lintegral_ofReal bi (Eventually.of_forall b0)]
      refine lintegral_congr fun x => ?_
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (b0 x)]
    erw [this, one_mul]
  · have := congrFun e g
    rw [Pi.sub_apply] at this
    rw [this]
    refine (norm_integral_le_of_norm_le (bi.mul_const ε) (Eventually.of_forall fun x => ?_)).trans
      (by rw [integral_mul_const, b1, one_mul])
    refine (LocallyBoundedOnSupport.le fun hx => (hV x (bV x hx)).2 g hg).trans (le_of_eq ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (b0 x)]
end abs
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem bump_re {V : Set (Sp n ℝ)} (hV : V ∈ 𝓝 1) : ∃ a : Sp n ℝ → ℝ, SmoothC (fun g => (a g : ℂ)) ∧
    Continuous a ∧ HasCompactSupport a ∧ (∀ x, 0 ≤ a x) ∧ a 1 = 1 ∧ ∀ x, a x ≠ 0 → x ∈ V := by
  obtain ⟨U, hU, hUV⟩ := (mem_nhds_induced _ _ _).1 hV
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (E := Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ) (x := fun i j => (1 : Sp n ℝ).val i j) (s := U) hU
  have cs : HasCompactSupport fun g : Sp n ℝ => f fun i j => g.val i j :=
    HasCompactSupport.comp_isClosedEmbedding h2 isClosedEmbedding_symplectic_val
  refine ⟨fun g => f fun i j => g.val i j, ⟨cs.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp),
    fun x => (f x : ℂ), Complex.ofRealCLM.contDiff.comp h3, fun _ => rfl⟩,
    h3.continuous.comp continuous_subtype_val, cs, fun x => (h4 ⟨_, rfl⟩).1, h5,
    fun x hx => hUV (h1 (subset_tsupport _ hx))⟩
theorem bump_A {V : Set (GA F S0 n)} (hV : V ∈ 𝓝 1) : ∃ a : GA F S0 n → ℝ, IsAdelicTestFunction (fun g => (a g : ℂ)) ∧
    Continuous a ∧ HasCompactSupport a ∧ (∀ x, 0 ≤ a x) ∧ a 1 ≠ 0 ∧ (∀ x, a x ≠ 0 → x ∈ V) ∧
    ∀ᶠ h in 𝓝 (1 : FiniteAdelicSymplecticGroup F S0 n), ∀ x, a ((1, h) * x) = a x := by
  obtain ⟨V1, h1, Vf, hf, e1⟩ := mem_nhds_prod_iff.1 (show V ∈ 𝓝 ((1, 1) : GA F S0 n) from hV)
  obtain ⟨Vr, hr, Vs, hs, e2⟩ := mem_nhds_prod_iff.1 (show V1 ∈ 𝓝 ((1, 1) : SAdicSymplecticGroup F S0 n) from h1)
  rw [nhds_pi, Filter.mem_pi] at hr hs
  obtain ⟨Ir, -, tr, htr, er⟩ := hr
  obtain ⟨Is, -, ts, hts, es⟩ := hs
  choose a ha using fun w => bump_re (htr w)
  choose ms hms using fun v => exists_Kvc (hts v)
  obtain ⟨mf, hmf, hmf'⟩ := exists_adelicCongruenceSp_subset_of_nhds_one hf
  let J : Subgroup (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n) :=
    (Subgroup.pi Set.univ fun v : S0 => Kvc n v.1 (ms v)).prod (KfG S0 n mf)
  have Jo : IsOpen (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)) :=
    (isOpen_set_pi Set.finite_univ fun v _ => Kvc_open _).prod (isOpen_adelicCongruenceSp hmf)
  have Jc : IsCompact (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)) :=
    (isCompact_univ_pi fun v => Kvc_compact _).prod (isCompact_adelicCongruenceSp mf)
  have key : ∀ x : GA F S0 n, (∏ w, a w (x.1.1 w)) *
      (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)).indicator 1 (x.1.2, x.2) ≠ 0 →
      (∀ w, a w (x.1.1 w) ≠ 0) ∧ (x.1.2, x.2) ∈ J := fun x hx =>
    ⟨fun w => Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hx) w (Finset.mem_univ _),
      Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul hx)⟩
  refine ⟨fun g => (∏ w, a w (g.1.1 w)) * (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)).indicator 1 (g.1.2, g.2),
    ⟨fun w g => a w g, J, fun w => (ha w).1, Jo, Jc, fun g => ?_⟩, ?_, ?_, fun x => ?_, ?_, fun x hx => ?_, ?_⟩
  · by_cases h : (g.1.2, g.2) ∈ (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)) <;> simp [h]
  · refine (continuous_finsetProd _ fun w _ => (ha w).2.1.comp (by fun_prop)).mul
      ((IsClopen.continuous_indicator ⟨Jc.isClosed, Jo⟩ continuous_const).comp (by fun_prop))
  · refine HasCompactSupport.intro' (K := ((Set.univ.pi fun w => tsupport (a w)) ×ˢ (Prod.fst '' (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)))) ×ˢ
      (Prod.snd '' (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)))) ?_ ?_ fun x hx => ?_
    · exact ((isCompact_univ_pi fun w => (ha w).2.2.1).prod (Jc.image continuous_fst)).prod
        (Jc.image continuous_snd)
    · exact (((isCompact_univ_pi fun w => (ha w).2.2.1).prod (Jc.image continuous_fst)).prod
        (Jc.image continuous_snd)).isClosed
    · by_contra h
      obtain ⟨k1, k2⟩ := key x h
      exact hx ⟨⟨fun w _ => subset_tsupport _ (k1 w), _, k2, rfl⟩, _, k2, rfl⟩
  · exact mul_nonneg (Finset.prod_nonneg fun w _ => (ha w).2.2.2.1 _)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  · have : ((1 : GA F S0 n).1.2, (1 : GA F S0 n).2) ∈ (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)) := J.one_mem
    beta_reduce
    rw [Set.indicator_of_mem this]
    simp [(ha _).2.2.2.2.1]
  · obtain ⟨k1, k2⟩ := key x hx
    exact e1 ⟨e2 ⟨er fun w _ => (ha w).2.2.2.2.2 _ (k1 w), es fun v _ => hms v _ (k2.1 v trivial)⟩,
      hmf' _ k2.2⟩
  · filter_upwards [(isOpen_adelicCongruenceSp hmf).mem_nhds (KfG S0 n mf).one_mem] with h hh x
    have hJ : ((1, h) : GS F S0 n × FiniteAdelicSymplecticGroup F S0 n) ∈ J := ⟨one_mem _, hh⟩
    have : (((1, h) * x : GA F S0 n).1.2, ((1, h) * x : GA F S0 n).2) = (1, h) * (x.1.2, x.2) := rfl
    rw [this]
    congr 1
    · simp
    · by_cases hx : (x.1.2, x.2) ∈ J
      · rw [Set.indicator_of_mem (J.mul_mem hJ hx), Set.indicator_of_mem hx]; rfl
      · rw [Set.indicator_of_notMem (fun h => hx ((J.mul_mem_cancel_left hJ).1 h)), Set.indicator_of_notMem hx]
theorem cnt (m : SymplecticMeasureData F S0 n) (hM : InMeas m) (hc : StCount S0 n) {Ω : Set (GA F S0 n)} (hΩ : IsCompact Ω) :
    ∃ C r : ℝ, ∀ g (f : GA F S0 n → ℝ≥0∞), Measurable f → (∀ γ ∈ ΓG S0 n, ∀ g, f (γ * g) = f g) →
      0 ≤ C * (1 + htA g) ^ r ∧ ∫⁻ x in (g⁻¹ * ·) ⁻¹' Ω, f x ∂m.μ ≤
        ENNReal.ofReal (C * (1 + htA g) ^ r) * ∫⁻ x in m.D, f x ∂m.μ := by
  have := m.haar
  have := hM.1
  obtain ⟨C, r, h⟩ := hc Ω hΩ
  refine ⟨C, r, fun g f fm fi => ⟨(Nat.cast_nonneg _).trans (h g 1).2, ?_⟩⟩
  refine lint_count m.fd (hΩ.measurableSet.preimage (measurable_const_mul _)) (fun x => ?_) fm fi
  have e : {γ : ΓG S0 n | γ.1 * x ∈ (g⁻¹ * ·) ⁻¹' Ω} = (fun γ => ⟨ιG S0 γ, mem_ΓG.2 ⟨γ, rfl⟩⟩) ''
      {γ : Sp n F | g⁻¹ * ιG S0 γ * x ∈ Ω} := by
    ext ⟨γ, hγ⟩
    obtain ⟨γ, rfl⟩ := mem_ΓG.1 hγ
    refine ⟨fun h => ⟨γ, by simpa [mul_assoc] using h, rfl⟩, ?_⟩
    rintro ⟨γ', h, e⟩
    rw [← e]; simpa [mul_assoc] using h
  rw [e]
  exact ⟨(h g x).1.image _, le_trans (Nat.cast_le.2 (Set.ncard_image_le (h g x).1)) (h g x).2⟩
theorem moderate (m : SymplecticMeasureData F S0 n) (hM : InMeas m) (hc : StCount S0 n) {α φ : GA F S0 n → ℂ}
    (ac : Continuous α) (as : HasCompactSupport α) (hφ : φ ∈ C2 (ΓG S0 n) (𝒩G S0 n) m.μ m.D) (c : ℂ) :
    Moderate (c • conv m.μ id α φ) := by
  have := m.haar
  have : IsFiniteMeasure (m.μ.restrict m.D) := ⟨by simpa using hM.2.2.1⟩
  obtain ⟨C, r, h⟩ := cnt m hM hc as
  obtain ⟨A, hA⟩ := ac.bounded_above_of_compact_support as
  have A0 : 0 ≤ A := (norm_nonneg _).trans (hA 1)
  have fin : ∫⁻ x in m.D, ‖φ x‖ₑ ∂m.μ ≠ ⊤ := (hφ.2.2.1.integrable (by norm_num)).2.ne
  refine ⟨‖c‖ * A * (∫⁻ x in m.D, ‖φ x‖ₑ ∂m.μ).toReal * C, r, fun g => ?_⟩
  obtain ⟨h0, h1⟩ := h g _ hφ.1.measurable.enorm fun γ hγ g => by rw [hφ.2.1 γ hγ]
  have e : conv m.μ id α φ g = ∫ x, α (g⁻¹ * x) * φ x ∂m.μ := by
    rw [← integral_mul_left_eq_self _ g]; simp [conv]
  have h2 : ‖conv m.μ id α φ g‖ₑ ≤ ENNReal.ofReal A * (ENNReal.ofReal (C * (1 + htA g) ^ r) *
      ∫⁻ x in m.D, ‖φ x‖ₑ ∂m.μ) := by
    rw [e]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_trans ?_ (mul_le_mul_right h1 _))
    rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_indicator
      (as.isCompact.measurableSet.preimage (measurable_const_mul _))]
    refine lintegral_mono fun x => ?_
    by_cases hx : α (g⁻¹ * x) = 0
    · simp [hx]
    · rw [Set.indicator_of_mem (by exact subset_tsupport _ hx), enorm_mul, ← ofReal_norm (α _)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hA _)) _
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) fin)) h2
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal A0,
    ENNReal.toReal_ofReal h0] at h3
  rw [Pi.smul_apply, norm_smul]
  exact (mul_le_mul_of_nonneg_left h3 (norm_nonneg c)).trans_eq (by ring)
theorem tDense : TDense := by
  intro F _ _ _ S0 n κ ψ m σ0 _ I hc σ hσ φ hφ Ω hΩ ε hε
  have := m.haar
  have := I.meas.1
  have step : ∀ φ ∈ σ, ∃ φ' ∈ σ, Moderate φ' ∧ (Moderate φ → ∃ C, ∀ g, ‖φ' g‖ ≤ C) ∧
      IsOpen {h : FiniteAdelicSymplecticGroup F S0 n | rt (1, h) φ' = φ'} ∧
      eLpNorm (φ - φ') 2 (m.μ.restrict m.D) ≤ ENNReal.ofReal (ε / 3) ∧ ∀ g ∈ Ω, ‖φ g - φ' g‖ ≤ ε / 3 := by
    intro φ hφ
    have c2 := hσ.1.1 hφ
    obtain ⟨V, hV, h⟩ := approx_id m.fd c2.1 c2.2.1 c2.2.2.1 hΩ (ε := ε / 3) (by positivity)
    obtain ⟨a, ta, ac, as, a0, a1, aV, aJ⟩ := bump_A hV
    obtain ⟨c, h1, h2⟩ := h a ac as a0 a1 aV
    have aC : Continuous fun x => (a x : ℂ) := Complex.continuous_ofReal.comp ac
    have sC : HasCompactSupport fun x => (a x : ℂ) := as.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
    refine ⟨_, σ.smul_mem c (conv_mem m.fd measurable_id (aC.integrable_of_hasCompactSupport sC)
      (LocallyBoundedOnSupport.of_cpt sC c2.1) hσ.1 hφ), moderate m I.meas hc aC sC c2 c, fun hm => ?_, ?_, h1, h2⟩
    · obtain ⟨C, hC⟩ := I.bdd φ _ c2.1 c2.2.1 c2.2.2.2 hm ta
      exact ⟨‖c‖ * C, fun g => by
        rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg _)⟩
    · refine ((stab (c • conv m.μ id (fun x => (a x : ℂ)) φ)).comap
        (MonoidHom.inr (SAdicSymplecticGroup F S0 n) (FiniteAdelicSymplecticGroup F S0 n))).isOpen_of_mem_nhds (g := 1) ?_
      filter_upwards [aJ] with h hh
      show rt (1, h) _ = _
      ext g
      simp only [rt, Pi.smul_apply, conv, id]
      rw [← integral_mul_left_eq_self (fun x => (a x : ℂ) * φ (g * x)) (1, h)]
      simp only [hh, mul_assoc]
  obtain ⟨φ1, m1, M1, -, -, a1, b1⟩ := step φ hφ
  obtain ⟨φ2, m2, -, B2, o2, a2, b2⟩ := step φ1 m1
  refine ⟨φ2, m2, B2 M1, o2, ?_, fun g hg => ?_⟩
  · rw [show φ - φ2 = (φ - φ1) + (φ1 - φ2) by abel]
    refine ((eLpNorm_add_le (by norm_num)).trans
      (add_le_add a1 a2)).trans_lt ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_lt_ofReal_iff hε]
    linarith
  · linarith [b1 g hg, b2 g hg, norm_sub_le_norm_sub_add_norm_sub (φ g) (φ1 g) (φ2 g)]
end SymplecticTransfer.WhittakerL2Bounds
end
end
section
open NumberField MeasureTheory Filter Topology
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.WhittakerL2Bounds
open AdelicSymplecticBasics
theorem zero_of_le {z c : ℝ≥0∞} (hc : c ≠ ⊤) (h : ∀ ε : ℝ, 0 < ε → z ≤ c * ENNReal.ofReal ε) : z = 0 := by
  have t : Tendsto (fun ε : ℝ => c * ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := c) (ENNReal.continuous_ofReal.tendsto 0) (Or.inr hc)
    simpa using this.mono_left nhdsWithin_le_nhds
  exact le_zero_iff.1 (ge_of_tendsto t (eventually_nhdsWithin_of_forall h))
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n)
theorem W_closed (hM : InMeas m) (hc : StCount S0 n) {φ : GA F S0 n → ℂ}
    (hφ : φ ∈ C2 (ΓG S0 n) (𝒩G S0 n) m.μ m.D) (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ φ' ∈ C2 (ΓG S0 n) (𝒩G S0 n) m.μ m.D,
      Wφ ψ m φ' = 0 ∧ eLpNorm (φ - φ') 2 (m.μ.restrict m.D) < ε) : Wφ ψ m φ = 0 := by
  have := m.haar
  have := E_fin m
  have : IsFiniteMeasure (m.μ.restrict m.D) := ⟨by simpa using hM.2.2.1⟩
  funext g₀
  obtain ⟨K, hK, hE⟩ := m.q.2.2.2
  obtain ⟨L, hL, hg⟩ := exists_compact_mem_nhds g₀
  have hKL := (hK.image continuous_subtype_val).mul hL
  obtain ⟨C, r, hC⟩ := cnt m hM hc hKL
  have one : MemLp (fun _ : GA F S0 n => (1 : ℂ)) 2 (m.μ.restrict m.D) := memLp_const 1
  have z : ∫⁻ g in L, ‖Wφ ψ m φ g‖ₑ ∂m.μ = 0 := by
    refine zero_of_le (c := ENNReal.ofReal (C * (1 + htA (1 : GA F S0 n)) ^ r) *
      eLpNorm (fun _ : GA F S0 n => (1 : ℂ)) 2 (m.μ.restrict m.D))
      (ENNReal.mul_ne_top (by simp) one.ne) fun ε hε => ?_
    obtain ⟨φ', h', w0, e⟩ := h (ENNReal.ofReal ε) (by simpa using hε)
    have dc : Continuous (φ - φ') := hφ.1.sub h'.1
    have h1 := (hC 1 (fun x => ‖(φ - φ') x‖ₑ) dc.measurable.enorm fun γ hγ g => by
      simp only [Pi.sub_apply, hφ.2.1 γ hγ, h'.2.1 γ hγ]).2
    simp only [inv_one, one_mul, Set.preimage_id'] at h1
    have h2 := holder one.aestronglyMeasurable (dc.aestronglyMeasurable (μ := m.μ.restrict m.D))
    simp only [enorm_one, one_mul] at h2
    have hm : Measurable (Function.uncurry fun (g : GA F S0 n) (u : adelicUnipotentRadicalSp S0 (wtB n)) => ‖(φ - φ') (u.1 * g)‖ₑ) :=
      (dc.measurable.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst)).enorm
    calc _ ≤ ∫⁻ g in L, ∫⁻ u in m.E, ‖(φ - φ') (u.1 * g)‖ₑ ∂m.ν ∂m.μ := by
          refine lintegral_mono fun g => ?_
          have : Wφ ψ m φ g = Wφ ψ m (φ - φ') g := by rw [W_sub ψ m hφ.1 h'.1, w0]; simp
          rw [this]
          refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun u => ?_))
          rw [enorm_mul, ← ofReal_norm (ψ.N _), ψ.N_norm]; simp
      _ = ∫⁻ u in m.E, ∫⁻ g in L, ‖(φ - φ') (u.1 * g)‖ₑ ∂m.μ ∂m.ν := lintegral_lintegral_swap hm.aemeasurable
      _ ≤ ∫⁻ _ in m.E, ∫⁻ g in Subtype.val '' K * L, ‖(φ - φ') g‖ₑ ∂m.μ ∂m.ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem₀ m.q.2.1.nullMeasurableSet] with u hu
          rw [← (measurePreserving_mul_left m.μ u.1).setLIntegral_comp_preimage_emb
            (measurableEmbedding_mulLeft u.1) (fun g => ‖(φ - φ') g‖ₑ)]
          exact lintegral_mono_set fun g hg => Set.mul_mem_mul ⟨u, hE hu, rfl⟩ hg
      _ ≤ _ := by
          rw [lintegral_const, Measure.restrict_apply_univ, m.q.2.2.1, mul_one, mul_assoc]
          exact h1.trans (mul_le_mul_right (h2.trans (mul_le_mul_right e.le _)) _)
  have wc := W_cont ψ m hφ.1
  rw [lintegral_eq_zero_iff wc.measurable.enorm] at z
  refine Measure.eqOn_open_of_ae_eq (μ := m.μ) (g := 0) ?_ isOpen_interior wc.continuousOn continuousOn_const
    (mem_interior_iff_mem_nhds.2 hg)
  refine (ae_restrict_of_ae_restrict_of_subset interior_subset z).mono fun x hx => ?_
  simpa using hx
theorem W_inj (hM : InMeas m) (hc : StCount S0 n) {σ} (hσ : IsCusp m σ) (hg : Generic ψ m σ) {φ}
    (hφ : φ ∈ σ) (h0 : Wφ ψ m φ = 0) : φ = 0 := by
  let τ : Submodule ℂ (GA F S0 n → ℂ) :=
    { carrier := {φ | φ ∈ σ ∧ Wφ ψ m φ = 0}
      zero_mem' := ⟨zero_mem _, funext fun g => by simp [Wφ]⟩
      add_mem' := fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨add_mem a b, funext fun g => by
        rw [W_add ψ m (hσ.1.1 a).1 (hσ.1.1 b).1, h, h']; simp⟩
      smul_mem' := fun c _ ⟨a, h⟩ => ⟨σ.smul_mem c a, funext fun g => by rw [W_smul, h]; simp⟩ }
  rcases hσ.2.2 τ (fun _ h => h.1) ⟨fun _ h => hσ.1.1 h.1, fun x f h => ⟨hσ.1.2.1 x f h.1, funext fun g => by
      simpa [Wφ, rt, mul_assoc] using congrFun h.2 (g * x)⟩, fun f hf h =>
      ⟨hσ.1.2.2 f hf fun ε hε => (h ε hε).imp fun _ h => ⟨h.1.1, h.2⟩,
        W_closed ψ m hM hc hf fun ε hε => (h ε hε).imp fun _ h => ⟨hσ.1.1 h.1.1, h.1.2, h.2⟩⟩⟩ with h | h
  · have : φ ∈ τ := ⟨hφ, h0⟩
    rwa [h, Submodule.mem_bot] at this
  · obtain ⟨f, hf, f0⟩ := hg
    exact absurd (congrFun (h.ge hf).2 1) f0
open Classical in
def realPlaceInclusionSp (S0 : Finset (Pl F)) (n : ℕ) (w : InfinitePlace F) : Sp n ℝ →* GA F S0 n :=
  (MonoidHom.inl _ _).comp ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => Sp n ℝ) w))
open Classical in
theorem w_real (I : InputsAB ψ m) (hn : 1 ≤ n) (hκ : (n : ℝ) < κ) (σ0 : Sigma0 F S0 n κ) (hc : StCount S0 n)
    (hd : StDense m) {σ} (hσ : IsCusp m σ) (hg : Generic ψ m σ) (w) (hC : Contains m σ (σ0.re w) (realPlaceEmbeddingSp w)) :
    ∃ u u', (σ0.re w).IsKFiniteVector (Kre n) u ∧ (σ0.re w).IsKFiniteVector (Kre n) u' ∧ ∃ x,
      wl (σ0.re w) (haarAny (unipotentRadicalSp (wtB n) ℝ)) (fun a => (ψ.re w (genericCharacterArg 2⁻¹ a.1))⁻¹) u u' x ≠ 0 := by
  by_contra! h
  have := m.haar
  have := I.meas.1
  have := I.meas.2.2.2.1 (haarAny _) inferInstance
  have := I.meas.2.2.2.2.2.1 (wtB n) (haarAny _) inferInstance
  have := sFinite_haarAny (G := Sp n ℝ)
  have je : ∀ x, realPlaceEmbeddingSp w x = realPlaceInclusionSp S0 n w x := fun _ => rfl
  have jc : Continuous (realPlaceInclusionSp S0 n w) :=
    ((continuous_mulSingle (A := fun _ => Sp n ℝ) w).prodMk continuous_const).prodMk continuous_const
  have hi := fun u u' hu hu' => co_re_int I.xi hn hκ σ0 w (u := u) (u' := u') hu hu' (haarAny _)
  have P0 : ∀ u, (σ0.re w).IsKFiniteVector (Kre n) u → ∀ φ ∈ σ, (∃ C, ∀ g, ‖φ g‖ ≤ C) → conv (haarAny _) (realPlaceInclusionSp S0 n w)
      (fun x => starRingEnd ℂ ((σ0.re w).co u u x)) φ = 0 := fun u hu φ hφ hb => by
    have mi := int_conj (hi u u hu hu)
    have c2 := hσ.1.1 hφ
    refine W_inj ψ m I.meas hc hσ hg (conv_mem m.fd jc.measurable mi (LocallyBoundedOnSupport.of_bdd hb) hσ.1 hφ) (funext fun g => ?_)
    rw [W_conv ψ m jc.measurable mi c2.1 (LocallyBoundedOnSupport.of_bdd hb)]
    obtain ⟨C, hb⟩ := hb
    have cm : ∀ a, g * (realPlaceInclusionSp S0 n w (g.1.1 w))⁻¹ * realPlaceInclusionSp S0 n w a = realPlaceInclusionSp S0 n w a * (g * (realPlaceInclusionSp S0 n w (g.1.1 w))⁻¹) :=
      fun a => by
        refine Prod.ext (Prod.ext (funext fun w' => ?_) ?_) ?_
        · by_cases e : w' = w
          · subst e; simp [realPlaceInclusionSp]
          · simp [realPlaceInclusionSp, Pi.mulSingle_eq_of_ne e]
        · simp [realPlaceInclusionSp]
        · simp [realPlaceInclusionSp]
    have := w_re I.bruhat (haarAny _) (unipotentRadicalSp_closed _) _ (σ0.re w) _ (Kre n) sep_re cut_re (hi u · hu) (h u · hu) hu
      (f := fun x => Wφ ψ m φ (g * (realPlaceInclusionSp S0 n w (g.1.1 w))⁻¹ * realPlaceInclusionSp S0 n w x))
      ((W_cont ψ m c2.1).comp (continuous_const.mul jc)) ⟨C, fun x => W_le ψ m fun _ _ => hb _⟩
      (fun a x => by
        rw [map_mul, ← mul_assoc, cm, mul_assoc, W_left ψ m I.meas c2.2.1, ← je, ψ.unipotentChar_realPlaceEmbedding]
        refine mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun w' => ?_, fun v => one_mem _, one_mem _⟩
        by_cases e : w' = w
        · subst e; simp [realPlaceInclusionSp]
        · simp [realPlaceInclusionSp, Pi.mulSingle_eq_of_ne e]) (g.1.1 w)
    simpa [mul_assoc] using this
  obtain ⟨φ₀, h₀, u₀, u0, e₀⟩ := hC
  have c₀ := hσ.1.1 h₀
  have P1 : ∀ u, (σ0.re w).IsKFiniteVector (Kre n) u → ∫ x, starRingEnd ℂ ((σ0.re w).co u u x) *
      (σ0.re w).co u₀ u₀ x ∂haarAny _ = 0 := fun u hu => by
    have mi := int_conj (hi u u hu hu)
    rw [← enorm_eq_zero]
    refine zero_of_le (c := (∫⁻ x, ‖starRingEnd ℂ ((σ0.re w).co u u x)‖ₑ ∂haarAny _) *
      eLpNorm φ₀ 2 (m.μ.restrict m.D)) (ENNReal.mul_ne_top mi.2.ne c₀.2.2.1.ne) fun ε hε => ?_
    obtain ⟨φ, hφ, hb, -, e, -⟩ := hd σ hσ φ₀ h₀ ∅ isCompact_empty ε hε
    have c2 := hσ.1.1 hφ
    have cd := hσ.1.1 (σ.sub_mem h₀ hφ)
    have z := integral_pairing_mul_right_swap m.fd mi jc.measurable c2.1 c2.2.1 c2.2.2.1 c₀.2.2.1
    have z0 := P0 u hu φ hφ hb
    simp only [funext_iff, conv] at z0
    simp only [z0, Pi.zero_apply, zero_mul, integral_zero] at z
    have sp : ∀ x, ∫ y in m.D, φ (y * realPlaceInclusionSp S0 n w x) * starRingEnd ℂ (φ₀ y) ∂m.μ = (σ0.re w).co u₀ u₀ x -
        ∫ y in m.D, (φ₀ - φ) (y * realPlaceInclusionSp S0 n w x) * starRingEnd ℂ (φ₀ y) ∂m.μ := fun x => by
      rw [← e₀, je, ← integral_sub]
      · simp [sub_mul]
      · exact (hσ.1.1 (hσ.1.2.1 _ _ h₀)).2.2.1.integrable_mul c₀.2.2.1.star
      · exact (hσ.1.1 (hσ.1.2.1 _ _ (σ.sub_mem h₀ hφ))).2.2.1.integrable_mul c₀.2.2.1.star
    have i2 := (pair_int mi (measurable_uncurry_mul_right jc.measurable cd.1) cd.2.2.1.ne
      (fun x _ => (eLpNorm_mul_right_restrict m.fd cd.2.1 (realPlaceInclusionSp S0 n w x)).le) c₀.2.2.1.star).integral_prod_left
    simp only [Function.uncurry, integral_const_mul, Pi.star_apply, ← starRingEnd_apply] at i2
    simp only [sp, mul_sub] at z
    rw [integral_sub (mi.mul_bdd (co_cont _ _ _).aestronglyMeasurable (Eventually.of_forall (co_le _ _ _))) i2,
      eq_comm, sub_eq_zero] at z
    rw [z, mul_assoc, ← lintegral_mul_const'' _ mi.1.enorm]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
    rw [enorm_mul]
    refine mul_le_mul_right ((enorm_integral_le_lintegral_enorm _).trans ?_) _
    have := holder (μ := m.μ.restrict m.D) c₀.1.aestronglyMeasurable
      (cd.1.comp (continuous_mul_const (realPlaceInclusionSp S0 n w x))).aestronglyMeasurable
    refine le_trans (le_of_eq (lintegral_congr fun y => ?_))
      (this.trans (mul_le_mul_right ((eLpNorm_mul_right_restrict m.fd cd.2.1 _).le.trans e.le) _))
    rw [enorm_mul, mul_comm]; simp [enorm]
  obtain ⟨hS, hK⟩ := I.orth (Sp n ℝ) (haarAny _) inferInstance inferInstance (σ0.re w)
  have hK := hK (Kre n) Kre_compact
  have op : IsOpen {u | inner ℂ u u₀ ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  obtain ⟨u, hu, ne⟩ := hK.exists_mem_open op ⟨u₀, inner_self_ne_zero.2 u0⟩
  obtain ⟨d, dp, hd⟩ := hS ⟨u, by rintro rfl; simp at ne, co_L2 _ _ _ (hi u u hu hu)⟩
  have := P1 u hu
  simp only [mul_comm (starRingEnd ℂ _)] at this
  rw [(hd u u u₀ u₀).2] at this
  refine mul_ne_zero (mul_ne_zero (inv_ne_zero (by exact_mod_cast dp.ne')) ne) ?_ this
  rw [← inner_conj_symm]; exact (map_ne_zero _).2 ne
theorem testNonvanishing : TestNonvanishingObligation := by
  intro F _ _ _ S0 n κ ψ m σ0 hn I sm hc hd _ _ hκ ⟨⟨σ, hσ, hg, hC⟩, hS⟩
  choose u u' hu hu' x hx using fun w => w_real ψ m I hn hκ σ0 hc hd hσ hg w (hC w)
  have : ∀ v : S0, ∃ u, (σ0.fin v).IsKFiniteVector (Kv n v.1) u ∧ ∃ x, wl (σ0.fin v) (haarAny (unipotentRadicalSp (wtB n) (Fv F v.1)))
      (fun a => (ψ.ψS v (genericCharacterArg 2⁻¹ a.1) : ℂ)⁻¹) u u x ≠ 0 := fun v => by
    obtain ⟨lam, ⟨u, hu, h0⟩, he⟩ := hS v
    have := I.meas.2.2.2.2.1 v.1 (haarAny _) inferInstance
    have := I.meas.2.2.2.2.2.2.1 (wtB n) v.1 (haarAny _) inferInstance
    exact ⟨u, hu, w_fin I.bruhat (haarAny _) (unipotentRadicalSp_closed _) _ _ _ I.orth lam ((sm _ _ _).1 hu) h0
      (σ0.sc v u u hu hu) fun a y hy => he a.1 a.2 y ((sm _ _ _).2 hy)⟩
  choose y hy z hz using this
  refine ⟨⟨u, u', fun w => ⟨hu w, hu' w⟩, y, y, fun v => ⟨hy v, hy v⟩⟩, fun h => ?_⟩
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ => ?_) (Finset.prod_ne_zero_iff.2 fun v _ => ?_)
    (congrFun h (x, z))
  · rw [TestVec.wre, dif_pos (x w).2]; exact hx w
  · rw [TestVec.wS, dif_pos (z v).2]; exact hz v
end SymplecticTransfer.WhittakerL2Bounds
end
end
section
namespace SymplecticTransfer
theorem tDense : SymplecticTransfer.TDense := WhittakerL2Bounds.tDense
theorem testOperatorCusp_holds : SymplecticTransfer.TestOperatorCuspObligation := WhittakerL2Bounds.testOperatorCusp
theorem testNonvanishing_holds : SymplecticTransfer.TestNonvanishingObligation := WhittakerL2Bounds.testNonvanishing
theorem whittakerBounded_holds : SymplecticTransfer.WhittakerBoundedObligation := WhittakerL2Bounds.whittakerBounded
end SymplecticTransfer
end
