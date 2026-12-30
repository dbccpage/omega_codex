import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.BumpPoincareSeries
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CasimirOperator
section
open MeasureTheory Filter Topology Pointwise
open scoped ENNReal InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.N
open SymplecticTransfer WhittakerL2Bounds
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
def closedInvariantToLp (hσ : ClosedInv Γ 𝒩 μ D σ) : σ →ₗ[ℂ] Lp ℂ 2 (μ.restrict D) where
  toFun φ := (hσ.1 φ.2).2.2.1.toLp _
  map_add' a b := by rw [← MemLp.toLp_add]; rfl
  map_smul' c a := by rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; rfl
def HS (hσ : ClosedInv Γ 𝒩 μ D σ) : Type := (LinearMap.range (closedInvariantToLp hσ)).topologicalClosure
variable (hσ : ClosedInv Γ 𝒩 μ D σ)
instance : NormedAddCommGroup (HS hσ) :=
  inferInstanceAs (NormedAddCommGroup (LinearMap.range (closedInvariantToLp hσ)).topologicalClosure)
instance : InnerProductSpace ℂ (HS hσ) :=
  inferInstanceAs (InnerProductSpace ℂ (LinearMap.range (closedInvariantToLp hσ)).topologicalClosure)
instance : CompleteSpace (HS hσ) := inferInstanceAs (CompleteSpace (LinearMap.range (closedInvariantToLp hσ)).topologicalClosure)
def jH : σ →ₗ[ℂ] HS hσ := (closedInvariantToLp hσ).codRestrict _ fun φ => Submodule.le_topologicalClosure _ ⟨φ, rfl⟩
theorem norm_hilbertEmbedding (φ : σ) : ‖jH hσ φ‖ = (eLpNorm φ.1 2 (μ.restrict D)).toReal :=
  Lp.norm_toLp _ (hσ.1 φ.2).2.2.1
theorem jH_ae_eq_restrict (φ : σ) : ((jH hσ φ).1 : H → ℂ) =ᵐ[μ.restrict D] φ.1 := MemLp.coeFn_toLp (hσ.1 φ.2).2.2.1
theorem exists_norm_sub_jH_lt (ψ : HS hσ) : ∀ δ > (0 : ℝ), ∃ φ, ‖ψ - jH hσ φ‖ < δ := fun δ hδ => by
  obtain ⟨_, ⟨φ, rfl⟩, h⟩ := Metric.mem_closure_iff.1 ψ.2 δ hδ
  exact ⟨φ, by rwa [dist_eq_norm] at h⟩
theorem denseRange_jH : DenseRange (jH hσ) := Metric.denseRange_iff.2 fun ψ δ hδ => by
  simpa [dist_eq_norm] using exists_norm_sub_jH_lt hσ ψ δ hδ
theorem inner_hilbertEmbedding (φ : σ) (w : HS hσ) :
    ⟪w, jH hσ φ⟫_ℂ = ∫ y in D, φ.1 y * starRingEnd ℂ ((w.1 : H → ℂ) y) ∂μ := by
  refine (L2.inner_def w.1 (jH hσ φ).1).trans (integral_congr_ae ?_)
  filter_upwards [jH_ae_eq_restrict hσ φ] with y hy
  rw [hy]; simp
variable (hD : IsFundamentalDomain Γ D μ)
include hD in
theorem hilbertEmbedding_injective : Function.Injective (jH hσ) := by
  rw [injective_iff_map_eq_zero]
  intro φ h
  have c := hσ.1 φ.2
  have h1 := norm_hilbertEmbedding hσ φ
  rw [h, norm_zero, eq_comm, ENNReal.toReal_eq_zero_iff, or_iff_left c.2.2.1.eLpNorm_ne_top] at h1
  exact Subtype.ext (zero_of_norm hD c.1 c.2.1 (by rw [← eLpNorm_two_sq₂ _ c.2.2.1.aestronglyMeasurable, h1]; simp))
def rtL (g : H) : σ →ₗ[ℂ] σ where
  toFun φ := ⟨rt g φ.1, hσ.2.1 g _ φ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
include hD in
theorem norm_hilbertEmbedding_rightTranslate (g) (φ : σ) : ‖jH hσ (rtL hσ g φ)‖ = ‖jH hσ φ‖ := by
  rw [norm_hilbertEmbedding, norm_hilbertEmbedding]; exact congrArg _ (eLpNorm_mul_right_restrict hD (hσ.1 φ.2).2.1 g)
def π0 (g : H) : HS hσ →L[ℂ] HS hσ := (jH hσ ∘ₗ rtL hσ g).extendOfNorm (jH hσ)
include hD
theorem π0_j (g φ) : π0 hσ g (jH hσ φ) = jH hσ (rtL hσ g φ) :=
  LinearMap.extendOfNorm_eq (denseRange_jH hσ) ⟨1, fun φ => by
    rw [LinearMap.comp_apply, norm_hilbertEmbedding_rightTranslate hσ hD, one_mul]⟩ φ
theorem π0_norm (g v) : ‖π0 hσ g v‖ = ‖v‖ :=
  (denseRange_jH hσ).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun φ => by
    rw [π0_j hσ hD, norm_hilbertEmbedding_rightTranslate hσ hD]
theorem π0_mul (g g' v) : π0 hσ (g * g') v = π0 hσ g (π0 hσ g' v) :=
  (denseRange_jH hσ).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun φ => by
    rw [π0_j hσ hD, π0_j hσ hD, π0_j hσ hD]; congr 1
    exact Subtype.ext (funext fun x => congrArg φ.1 (mul_assoc x g g').symm)
theorem π0_one (v) : π0 hσ 1 v = v :=
  (denseRange_jH hσ).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun φ => by
    rw [π0_j hσ hD]; congr 1
    exact Subtype.ext (funext fun x => congrArg φ.1 (mul_one x))
theorem π0_near (v) (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ y in 𝓝 (1 : H), ‖π0 hσ y v - v‖ ≤ δ := by
  obtain ⟨φ, hφ⟩ := exists_norm_sub_jH_lt hσ v (δ / 3) (by positivity)
  have c := hσ.1 φ.2
  filter_upwards [eventually_eLpNorm_sub_mul_right_le hD c.1 c.2.1 c.2.2.1 (ENNReal.ofReal (δ / 3)) (by simpa using hδ)] with y hy
  have h1 : ‖jH hσ φ - π0 hσ y (jH hσ φ)‖ ≤ δ / 3 := by
    rw [π0_j hσ hD, ← map_sub, norm_hilbertEmbedding]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hy
  have h2 := π0_norm hσ hD y (v - jH hσ φ)
  have e : π0 hσ y v - v = π0 hσ y (v - jH hσ φ) - (jH hσ φ - π0 hσ y (jH hσ φ)) - (v - jH hσ φ) := by
    rw [map_sub]; abel
  rw [e]
  linarith [norm_sub_le (π0 hσ y (v - jH hσ φ) - (jH hσ φ - π0 hσ y (jH hσ φ))) (v - jH hσ φ),
    norm_sub_le (π0 hσ y (v - jH hσ φ)) (jH hσ φ - π0 hσ y (jH hσ φ))]
theorem π0_cont (v) : Continuous fun g => π0 hσ g v := continuous_iff_continuousAt.2 fun g₀ => by
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  have t : Tendsto (fun g => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
    simpa using (continuous_const_mul g₀⁻¹).tendsto g₀
  filter_upwards [t.eventually (π0_near hσ hD v (δ / 2) (by positivity))] with g hg
  rw [dist_eq_norm, ← mul_inv_cancel_left g₀ g, π0_mul hσ hD, ← map_sub, π0_norm hσ hD]
  linarith
section op
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (ν : Measure X) [IsFiniteMeasureOnCompacts ν] [SFinite ν] {j : X → H} {α : X → ℂ}
theorem integrable_smul_rep_apply (hj : Continuous j) (hα : Continuous α) (hs : HasCompactSupport α) (v) :
    Integrable (fun x => α x • π0 hσ (j x) v) ν :=
  (hα.smul ((π0_cont hσ hD v).comp hj)).integrable_of_hasCompactSupport hs.smul_right
theorem integral_smul_rep_jH_eq_jH_conv (hj : Continuous j) (hα : Continuous α) (hs : HasCompactSupport α) (φ : σ) :
    ∃ h : conv ν j α φ.1 ∈ σ, ∫ x, α x • π0 hσ (j x) (jH hσ φ) ∂ν = jH hσ ⟨_, h⟩ := by
  have c := hσ.1 φ.2
  have ai := hα.integrable_of_hasCompactSupport (μ := ν) hs
  refine ⟨conv_mem hD hj.measurable ai (E2.lb hj hs c.1) hσ φ.2, ext_inner_left ℂ fun w => ?_⟩
  rw [← integral_inner (integrable_smul_rep_apply hσ hD ν hj hα hs _), inner_hilbertEmbedding]
  simp only [inner_smul_right, π0_j hσ hD, inner_hilbertEmbedding]
  exact (pair ai (measurable_uncurry_mul_right hj.measurable c.1) c.2.2.1.eLpNorm_ne_top (fun x _ => (eLpNorm_mul_right_restrict hD c.2.1 (j x)).le)
    (Lp.memLp w.1).star).symm
theorem norm_integral_smul_rep_sub_smul_le (hj : Continuous j) {a : X → ℝ} (ha : Continuous a) (hs : HasCompactSupport a)
    (h0 : ∀ x, 0 ≤ a x) {v} {δ : ℝ} (h : ∀ x, a x ≠ 0 → ‖π0 hσ (j x) v - v‖ ≤ δ) :
    ‖∫ x, (a x : ℂ) • π0 hσ (j x) v ∂ν - ((∫ x, a x ∂ν : ℝ) : ℂ) • v‖ ≤ (∫ x, a x ∂ν) * δ := by
  have ai := ha.integrable_of_hasCompactSupport (μ := ν) hs
  have ai' : Integrable (fun x => (a x : ℂ)) ν := ai.ofReal
  rw [← integral_complex_ofReal, ← integral_smul_const, ← integral_sub (integrable_smul_rep_apply hσ hD ν hj (α := fun x => (a x : ℂ))
    (Complex.continuous_ofReal.comp ha) (hs.comp_left (g := fun t : ℝ => (t : ℂ)) rfl) v)
    (ai'.smul_const v), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (ai.mul_const δ) (.of_forall fun x => ?_)
  rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (h0 x)]
  by_cases e : a x = 0
  · simp [e]
  · exact mul_le_mul_of_nonneg_left (h x e) (h0 x)
end op
def IntegratedRepresentationOperator {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (ν : Measure X) [IsFiniteMeasureOnCompacts ν] [SFinite ν] {j : X → H} {α : X → ℂ} (hj : Continuous j)
    (hα : Continuous α) (hs : HasCompactSupport α) : HS hσ →L[ℂ] HS hσ :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ x, α x • π0 hσ (j x) v ∂ν
      map_add' := fun v w => by
        simp only [map_add, smul_add]
        exact integral_add (integrable_smul_rep_apply hσ hD ν hj hα hs v) (integrable_smul_rep_apply hσ hD ν hj hα hs w)
      map_smul' := fun c v => by
        simp only [map_smul, RingHom.id_apply, smul_comm (α _) c, integral_smul] }
    (∫ x, ‖α x‖ ∂ν) fun v => by
      rw [← integral_mul_const]
      exact norm_integral_le_of_norm_le ((hα.integrable_of_hasCompactSupport hs).norm.mul_const _)
        (.of_forall fun x => by rw [norm_smul, π0_norm hσ hD])
omit hD in
theorem count {S : Set H} (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite) (hS : IsCompact S) : ∃ N : ℝ, 0 ≤ N ∧
    ∀ x, {γ : Γ | γ.1 * x ∈ S}.Finite ∧ ({γ : Γ | γ.1 * x ∈ S}.ncard : ℝ) ≤ N := by
  have fin := hΓ _ (hS.mul hS.inv)
  refine ⟨((S * S⁻¹) ∩ Γ).ncard, Nat.cast_nonneg _, fun x => ?_⟩
  rcases {γ : Γ | γ.1 * x ∈ S}.eq_empty_or_nonempty with e | ⟨γ₀, h₀⟩
  · simp [e]
  have m : ∀ γ ∈ {γ : Γ | γ.1 * x ∈ S}, γ.1 * γ₀.1⁻¹ ∈ (S * S⁻¹) ∩ Γ := fun γ h =>
    ⟨⟨_, h, _, Set.inv_mem_inv.2 h₀, by simp [mul_assoc]⟩, mul_mem γ.2 (inv_mem γ₀.2)⟩
  have i : Set.InjOn (fun γ : Γ => γ.1 * γ₀.1⁻¹) {γ : Γ | γ.1 * x ∈ S} := fun a _ b _ h =>
    Subtype.ext (mul_right_cancel h)
  exact ⟨Set.Finite.of_injOn m i fin, by exact_mod_cast Set.ncard_le_ncard_of_injOn _ m i fin⟩
theorem conv_pt (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite) {α : H → ℂ} (hα : Continuous α)
    (hs : HasCompactSupport α) {K : Set H} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : σ, ∀ g ∈ K, ‖conv μ id α φ.1 g‖ ≤ C * ‖jH hσ φ‖ := by
  obtain ⟨N, N0, hN⟩ := count hΓ (hK.mul hs)
  have aL : MemLp α 2 μ := hα.memLp_of_hasCompactSupport hs
  refine ⟨(eLpNorm α 2 μ).toReal * Real.sqrt N, by positivity, fun φ g hg => ?_⟩
  have c := hσ.1 φ.2
  set S := K * tsupport α
  have Sm : MeasurableSet S := (hK.mul hs).measurableSet
  have m1 : Measurable fun x => S.indicator φ.1 (g * x) :=
    (c.1.measurable.indicator Sm).comp (measurable_const_mul g)
  have h1 : ‖conv μ id α φ.1 g‖ₑ ≤ eLpNorm α 2 μ * eLpNorm (fun x => S.indicator φ.1 (g * x)) 2 μ := by
    refine (enorm_integral_le_lintegral_enorm _).trans (le_trans (lintegral_mono fun x => ?_)
      (holder hα.aestronglyMeasurable m1.aestronglyMeasurable))
    by_cases e : α x = 0
    · simp [e]
    · rw [enorm_mul, Set.indicator_of_mem (Set.mul_mem_mul hg (subset_tsupport _ e))]; rfl
  have h2 : eLpNorm (fun x => S.indicator φ.1 (g * x)) 2 μ ≤
      ENNReal.ofReal (Real.sqrt N) * eLpNorm φ.1 2 (μ.restrict D) := by
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, eLpNorm_two_sq₂ _ m1.aestronglyMeasurable,
      eLpNorm_two_sq₂ _ c.2.2.1.aestronglyMeasurable,
      lintegral_mul_left_eq_self (fun x => ‖S.indicator φ.1 x‖ₑ ^ 2) g, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt N0]
    refine le_trans (le_of_eq ?_) (lint_count hD Sm hN (f := fun x => ‖φ.1 x‖ₑ ^ 2)
      (c.1.measurable.enorm.pow_const 2) fun γ hγ g => by rw [c.2.1 γ hγ])
    rw [← lintegral_indicator Sm]
    exact lintegral_congr fun x => by by_cases e : x ∈ S <;> simp [e]
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top aL.eLpNorm_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    c.2.2.1.eLpNorm_ne_top)) (h1.trans (mul_le_mul_right h2 _))
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h3
  rw [norm_hilbertEmbedding, mul_assoc]; exact h3
end EisensteinContinuation.N
end
end
section
open MeasureTheory Filter Topology Pointwise
open scoped ENNReal InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.N
open SymplecticTransfer WhittakerL2Bounds
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
variable (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ)
  (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite) {α : H → ℂ} (hα : Continuous α) (hs : HasCompactSupport α)
include hα hs in
theorem integrable_testFunction_mul_translate {φ : H → ℂ} (c : Continuous φ) (g : H) : Integrable (fun x => α x * φ (g * id x)) μ :=
  conv_int measurable_id (hα.integrable_of_hasCompactSupport hs) c (LocallyBoundedOnSupport.of_cpt hs c) g
def evL (g : H) : σ →ₗ[ℂ] ℂ where
  toFun φ := WhittakerL2Bounds.conv μ id α φ.1 g
  map_add' a b := by
    simp only [WhittakerL2Bounds.conv, Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add (integrable_testFunction_mul_translate hα hs (hσ.1 a.2).1 g) (integrable_testFunction_mul_translate hα hs (hσ.1 b.2).1 g)
  map_smul' c a := by
    simp only [WhittakerL2Bounds.conv, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← integral_const_mul,
      mul_left_comm]
def ev (g : H) : HS hσ →L[ℂ] ℂ := (evL hσ hα hs g).extendOfNorm (jH hσ)
include hD hΓ
theorem ev_j (g φ) : ev hσ hα hs g (jH hσ φ) = WhittakerL2Bounds.conv μ id α φ.1 g := by
  obtain ⟨C, -, hC⟩ := conv_pt hσ hD hΓ hα hs (isCompact_singleton (x := g))
  exact LinearMap.extendOfNorm_eq (denseRange_jH hσ) ⟨C, fun φ => hC φ g rfl⟩ φ
theorem ev_bd {K : Set H} (hK : IsCompact K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ∀ g ∈ K, ‖ev hσ hα hs g v‖ ≤ C * ‖v‖ := by
  obtain ⟨C, h0, hC⟩ := conv_pt hσ hD hΓ hα hs hK
  exact ⟨C, h0, fun v g hg => LinearMap.norm_extendOfNorm_apply_le (denseRange_jH hσ) C (fun φ => hC φ g hg) v⟩
theorem ev_mem (v : HS hσ) : ∃ h : (fun g => ev hσ hα hs g v) ∈ σ,
    jH hσ ⟨_, h⟩ = IntegratedRepresentationOperator hσ hD μ continuous_id hα hs v := by
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.1 (denseRange_jH hσ v)
  choose φ hφ using hu
  choose m hm using fun n => integral_smul_rep_jH_eq_jH_conv hσ hD μ continuous_id hα hs (φ n)
  set R := IntegratedRepresentationOperator hσ hD μ continuous_id hα hs
  have hm' : ∀ n, R (u n) = jH hσ ⟨_, m n⟩ := fun n => hφ n ▸ hm n
  have e : ∀ n g, ev hσ hα hs g (u n) = WhittakerL2Bounds.conv μ id α (φ n).1 g := fun n g => hφ n ▸ ev_j hσ hD hΓ hα hs g _
  have n0 : Tendsto (fun n => ‖v - u n‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := v).sub hl).norm
  have un : ∀ K, IsCompact K → ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ g ∈ K,
      ‖ev hσ hα hs g v - WhittakerL2Bounds.conv μ id α (φ n).1 g‖ < δ := fun K hK δ hδ => by
    obtain ⟨C, -, hC⟩ := ev_bd hσ hD hΓ hα hs hK
    filter_upwards [(by simpa using n0.const_mul C : Tendsto (fun n => C * ‖v - u n‖) _ (𝓝 0)).eventually_lt_const
      hδ] with n hn g hg
    rw [← e, ← map_sub]; exact (hC _ g hg).trans_lt hn
  have ct : Continuous fun g => ev hσ hα hs g v := by
    refine TendstoLocallyUniformly.continuous (F := fun n => WhittakerL2Bounds.conv μ id α (φ n).1) (p := atTop)
      (tendstoLocallyUniformly_iff_forall_isCompact.2 fun K hK => Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_)
      (Eventually.frequently (.of_forall fun n => (hσ.1 (m n)).1))
    simpa only [dist_eq_norm] using un K hK δ hδ
  have pt : ∀ g, Tendsto (fun n => WhittakerL2Bounds.conv μ id α (φ n).1 g) atTop (𝓝 (ev hσ hα hs g v)) := fun g => by
    simpa only [Function.comp_def, e] using ((ev hσ hα hs g).continuous.tendsto v).comp hl
  have h1 : Tendsto (fun n => (R (u n)).1) atTop (𝓝 (R v).1) :=
    (continuous_subtype_val.comp R.continuous).continuousAt.tendsto.comp hl
  have ae : ((R v).1 : H → ℂ) =ᵐ[μ.restrict D] fun g => ev hσ hα hs g v := by
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
    have h2 : ∀ᵐ y ∂μ.restrict D, ∀ n, ((R (u n)).1 : H → ℂ) y = WhittakerL2Bounds.conv μ id α (φ n).1 y :=
      ae_all_iff.2 fun n => by rw [hm']; exact jH_ae_eq_restrict hσ _
    filter_upwards [hae, h2] with y hy h2
    simp only [h2] at hy
    exact tendsto_nhds_unique hy ((pt y).comp hns.tendsto_atTop)
  have mL := (memLp_congr_ae ae).1 (Lp.memLp _)
  have c2 : (fun g => ev hσ hα hs g v) ∈ C2 Γ 𝒩 μ D := by
    refine ⟨ct, fun γ hγ g => tendsto_nhds_unique (pt _) (by
      simpa only [(hσ.1 (m _)).2.1 γ hγ] using pt g), mL, fun U hU ν E q g => ?_⟩
    obtain ⟨K, hK, hEK⟩ := q.2.2.2
    have : IsProbabilityMeasure (ν.restrict E) := ⟨by simp [q.2.2.1]⟩
    have := q.1
    have io : ∀ {f : U → ℂ}, Continuous f → IntegrableOn f E ν := fun hf =>
      (hf.continuousOn.integrableOn_compact hK).mono_set hEK
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ hδ => ?_)
    obtain ⟨n, hn⟩ := (un _ (hK.image (continuous_subtype_val.mul (continuous_const (y := g)))) δ hδ).exists
    have cc := continuous_subtype_val.mul (continuous_const (X := U) (y := g))
    have h0 := (hσ.1 (m n)).2.2.2 U hU ν E q g
    rw [zero_add, ← sub_zero (∫ _ in _, _ ∂_), ← h0,
      ← integral_sub (io (f := fun u => ev hσ hα hs (u.1 * g) v) (ct.comp cc))
        (io (f := fun u => WhittakerL2Bounds.conv μ id α (φ n).1 (u.1 * g)) ((hσ.1 (m n)).1.comp cc))]
    refine (norm_integral_le_of_norm_le_const (C := δ) ?_).trans (by simp)
    filter_upwards [ae_restrict_mem₀ q.2.1.nullMeasurableSet] with a ha
    exact (hn _ ⟨a, hEK ha, rfl⟩).le
  have mem : (fun g => ev hσ hα hs g v) ∈ σ := hσ.2.2 _ c2 fun δ hδ => by
    obtain ⟨n, hn⟩ := (((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h1).eventually_lt_const hδ).exists
    refine ⟨_, m n, lt_of_eq_of_lt ?_ hn⟩
    rw [eLpNorm_sub_comm]
    refine eLpNorm_congr_ae (EventuallyEq.sub ?_ ae.symm)
    rw [hm']; exact (jH_ae_eq_restrict hσ ⟨_, m n⟩).symm
  exact ⟨mem, Subtype.ext (Lp.ext ((jH_ae_eq_restrict hσ _).trans ae.symm))⟩
omit hα hs
theorem irr (hir : ∀ σ' ≤ σ, ClosedInv Γ 𝒩 μ D σ' → σ' = ⊥ ∨ σ' = σ) (Z : Submodule ℂ (HS hσ))
    (hZ : IsClosed (Z : Set (HS hσ))) (hi : ∀ g, ∀ x ∈ Z, π0 hσ g x ∈ Z) : Z = ⊥ ∨ Z = ⊤ := by
  set σ' := (Z.comap (jH hσ)).map σ.subtype
  have le : σ' ≤ σ := Submodule.map_subtype_le _ _
  have mem : ∀ φ : σ, φ.1 ∈ σ' ↔ jH hσ φ ∈ Z := fun φ =>
    ⟨fun ⟨x, h, e⟩ => Subtype.ext e ▸ h, fun h => ⟨φ, h, rfl⟩⟩
  rcases hir σ' le ⟨fun _ h => hσ.1 (le h), fun g φ h => (mem (rtL hσ g ⟨φ, le h⟩)).2
      (π0_j hσ hD g _ ▸ hi g _ ((mem ⟨φ, le h⟩).1 h)), fun φ c h => by
      have m : φ ∈ σ := hσ.2.2 φ c fun δ hδ => let ⟨a, b, d⟩ := h δ hδ; ⟨a, le b, d⟩
      refine (mem ⟨φ, m⟩).2 (hZ.closure_subset (Metric.mem_closure_iff.2 fun δ hδ => ?_))
      obtain ⟨a, b, d⟩ := h (ENNReal.ofReal δ) (by simpa using hδ)
      refine ⟨_, (mem ⟨a, le b⟩).1 b, ?_⟩
      rw [dist_eq_norm, ← map_sub, norm_hilbertEmbedding]
      exact ENNReal.toReal_lt_of_lt_ofReal d⟩ with h | h
  · refine .inl ((Submodule.eq_bot_iff _).2 fun w hw => ?_)
    by_contra hne
    have wp : 0 < ‖w‖ := norm_pos_iff.2 hne
    obtain ⟨V, hV, hVo, h1⟩ := mem_nhds_iff.1 (π0_near hσ hD w (‖w‖ / 2) (by positivity))
    obtain ⟨a, a1, a0, as, ar⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : H)))
      hVo.isClosed_compl (by simpa using h1)
    have ac : Continuous fun x => (a x : ℂ) := Complex.continuous_ofReal.comp a.continuous
    have as' : HasCompactSupport fun x => (a x : ℂ) := as.comp_left (g := fun t : ℝ => (t : ℂ)) rfl
    obtain ⟨m, e⟩ := ev_mem hσ hD hΓ ac as' w
    have : CompleteSpace Z := hZ.completeSpace_coe
    have mZ : IntegratedRepresentationOperator hσ hD μ continuous_id ac as' w ∈ Z := by
      rw [← Z.orthogonal_orthogonal, Submodule.mem_orthogonal]
      intro u hu
      refine (integral_inner (integrable_smul_rep_apply hσ hD μ continuous_id ac as' w) u).symm.trans ?_
      simp only [inner_smul_right, (Submodule.mem_orthogonal' _ _).1 hu _ (hi _ w hw), mul_zero, integral_zero]
    have z := (mem ⟨_, m⟩).2 (e ▸ mZ)
    rw [h, Submodule.mem_bot] at z
    have z2 : ∫ x, (a x : ℂ) • π0 hσ (id x) w ∂μ = 0 := e.symm.trans (by
      rw [show (⟨_, m⟩ : σ) = 0 from Subtype.ext z, map_zero])
    have := norm_integral_smul_rep_sub_smul_le hσ hD μ continuous_id a.continuous as (fun x => (ar x).1) (v := w) (δ := ‖w‖ / 2)
      fun x hx => hV (not_not.1 fun h => hx (a0 h))
    have ip : 0 < ∫ x, a x ∂μ := a.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero as
      (fun x => (ar x).1) (x := 1) (by rw [a1 rfl]; simp)
    rw [z2, zero_sub, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg ip.le] at this
    nlinarith
  · refine .inr (top_unique fun v _ => (hZ.closure_subset_iff (s := Set.range (jH hσ))).2 ?_ (denseRange_jH hσ v))
    rintro _ ⟨φ, rfl⟩
    exact (mem φ).1 (h.ge φ.2)
omit hD hΓ
theorem hs_bd (hf : μ D < ⊤) (S : HS hσ →L[ℂ] HS hσ) (ℓ : H → HS hσ →L[ℂ] ℂ)
    (h1 : ∀ v, ∃ h : (fun g => ℓ g v) ∈ σ, S v = jH hσ ⟨_, h⟩) (h2 : ∀ v, ∃ B, ∀ g, ‖ℓ g v‖ ≤ B) :
    ∃ M : ℝ, ∀ (k : ℕ) (e : Fin k → HS hσ), Orthonormal ℂ e → ∑ i, ‖S (e i)‖ ^ 2 ≤ M := by
  obtain ⟨C, hC⟩ := banach_steinhaus h2
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  refine ⟨C ^ 2 * (μ.restrict D).real Set.univ, fun k e he => ?_⟩
  choose m hm using h1
  have q : ∀ v, ‖S v‖ ^ 2 = ∫ g in D, ‖ℓ g v‖ ^ 2 ∂μ := fun v => by
    have := inner_hilbertEmbedding hσ ⟨_, m v⟩ (jH hσ ⟨_, m v⟩)
    rw [inner_self_eq_norm_sq_to_K, integral_congr_ae (g := fun g => ((‖ℓ g v‖ ^ 2 : ℝ) : ℂ)) (by
      filter_upwards [jH_ae_eq_restrict hσ ⟨_, m v⟩] with y hy
      rw [hy]; simp [Complex.mul_conj']), integral_complex_ofReal] at this
    rw [hm]; exact Complex.ofReal_injective (by rw [← this]; push_cast; rfl)
  have it : ∀ v, Integrable (fun g => ‖ℓ g v‖ ^ 2) (μ.restrict D) := fun v =>
    (memLp_two_iff_integrable_sq_norm (hσ.1 (m v)).2.2.1.aestronglyMeasurable).1 (hσ.1 (m v)).2.2.1
  simp only [q]
  rw [← integral_finsetSum _ fun i _ => it _, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono (integrable_finsetSum _ fun i _ => it _) (integrable_const _) fun g => ?_
  have := he.sum_inner_products_le (s := Finset.univ) ((InnerProductSpace.toDual ℂ _).symm (ℓ g))
  simp only [← norm_inner_symm ((InnerProductSpace.toDual ℂ _).symm (ℓ g)), InnerProductSpace.toDual_symm_apply,
    LinearIsometryEquiv.norm_map] at this
  exact this.trans (pow_le_pow_left₀ (norm_nonneg _) (hC g) 2)
end EisensteinContinuation.N
end
end
section
open MeasureTheory Filter Topology Pointwise
open scoped ENNReal InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.N
open SymplecticTransfer WhittakerL2Bounds
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
theorem fd_gen (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ)
    (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite) (hF : M.StFd) (hf : μ D < ⊤) (V : Submodule ℂ (HS hσ))
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (ν : Measure X) [IsFiniteMeasureOnCompacts ν] [SFinite ν] [ν.IsOpenPosMeasure] {j : X → H} (hj : Continuous j)
    {a : H → ℝ} (ac : Continuous a) (as : HasCompactSupport a) (a0 : ∀ x, 0 ≤ a x) (a1 : a 1 ≠ 0)
    (aU : ∀ x, a x ≠ 0 → ∀ v ∈ V, ‖π0 hσ x v - v‖ ≤ 1 / 4 * ‖v‖)
    {e : X → ℝ} (ec : Continuous e) (es : HasCompactSupport e) (e0 : ∀ x, 0 ≤ e x) {x₀} (e1 : e x₀ ≠ 0)
    (eU : ∀ x, e x ≠ 0 → ∀ v ∈ V, ‖π0 hσ (j x) v - v‖ ≤ 1 / 4 * ‖v‖)
    (ac' : Continuous fun x => (a x : ℂ)) (as' : HasCompactSupport fun x => (a x : ℂ))
    (hbd : ∀ v, ∃ B, ∀ g, ‖WhittakerL2Bounds.conv ν j (fun x => (e x : ℂ)) (fun g => ev hσ ac' as' g v) g‖ ≤ B) :
    FiniteDimensional ℂ V := by
  have ec' : Continuous fun x => (e x : ℂ) := Complex.continuous_ofReal.comp ec
  have es' : HasCompactSupport fun x => (e x : ℂ) := es.comp_left (g := fun t : ℝ => (t : ℂ)) rfl
  set A := IntegratedRepresentationOperator hσ hD μ continuous_id ac' as'
  set B := IntegratedRepresentationOperator hσ hD ν hj ec' es'
  have Ia : 0 < ∫ x, a x ∂μ := ac.integral_pos_of_hasCompactSupport_nonneg_nonzero as a0 a1
  have Ie : 0 < ∫ x, e x ∂ν := ec.integral_pos_of_hasCompactSupport_nonneg_nonzero es e0 e1
  choose m hm using ev_mem hσ hD hΓ ac' as'
  have ct := fun v => (hσ.1 (m v)).1
  have it := fun v g => WhittakerL2Bounds.conv_int hj.measurable (ec'.integrable_of_hasCompactSupport (μ := ν)
    es') (ct v) (E2.lb hj es' (ct v)) g
  let ℓ : H → HS hσ →L[ℂ] ℂ := fun g => LinearMap.mkContinuousOfExistsBound
    { toFun := fun v => WhittakerL2Bounds.conv ν j (fun x => (e x : ℂ)) (fun g => ev hσ ac' as' g v) g
      map_add' := fun v w => by
        simp only [WhittakerL2Bounds.conv, map_add, mul_add]; exact integral_add (it v g) (it w g)
      map_smul' := fun c v => by
        simp only [WhittakerL2Bounds.conv, map_smul, smul_eq_mul, RingHom.id_apply, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x => mul_left_comm _ _ _) } (by
      obtain ⟨C, -, hC⟩ := ev_bd hσ hD hΓ ac' as' (es'.image (continuous_const_mul g |>.comp hj))
      refine ⟨(∫ x, ‖(e x : ℂ)‖ ∂ν) * C, fun v => ?_⟩
      rw [mul_assoc, ← integral_mul_const]
      exact norm_integral_le_of_norm_le ((ec'.integrable_of_hasCompactSupport es').norm.mul_const _)
        (.of_forall fun x => WhittakerL2Bounds.LocallyBoundedOnSupport.le fun h => hC v _ ⟨x, subset_tsupport _ h, rfl⟩))
  obtain ⟨M0, hM⟩ := hs_bd hσ hf (B.comp A) ℓ (fun v => by
    obtain ⟨h, e⟩ := integral_smul_rep_jH_eq_jH_conv hσ hD ν hj ec' es' ⟨_, m v⟩
    exact ⟨h, (congrArg B (hm v).symm).trans e⟩) hbd
  set c : ℝ := (∫ x, e x ∂ν) * ∫ x, a x ∂μ with hc
  have c0 : 0 < c := mul_pos Ie Ia
  refine hF _ (((c⁻¹ : ℝ) : ℂ) • B.comp A) ⟨c⁻¹ ^ 2 * M0, fun k u hu => ?_⟩ V fun v hv => ?_
  · simp only [smul_apply, norm_smul, mul_pow, ← Finset.mul_sum, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 c0.le)]
    exact mul_le_mul_of_nonneg_left (hM k u hu) (by positivity)
  · have h1 : ‖A v - _‖ ≤ _ := norm_integral_smul_rep_sub_smul_le hσ hD μ continuous_id ac as a0 fun x hx => aU x hx v hv
    have h2 : ‖B v - _‖ ≤ _ := norm_integral_smul_rep_sub_smul_le hσ hD ν hj ec es e0 fun x hx => eU x hx v hv
    have h3 : ∀ w, ‖B w‖ ≤ (∫ x, e x ∂ν) * ‖w‖ := fun w => by
      rw [← integral_mul_const]
      exact norm_integral_le_of_norm_le ((ec.integrable_of_hasCompactSupport es).mul_const _)
        (.of_forall fun x => by
          rw [norm_smul, π0_norm hσ hD, Complex.norm_real, Real.norm_of_nonneg (e0 x)])
    set Ja := ∫ x, a x ∂μ
    set Je := ∫ x, e x ∂ν
    have e : (((c⁻¹ : ℝ) : ℂ) • B.comp A) v - v =
        ((c⁻¹ : ℝ) : ℂ) • (B (A v - (Ja : ℂ) • v) + (Ja : ℂ) • (B v - (Je : ℂ) • v)) := by
      have : ((c⁻¹ : ℝ) : ℂ) * ((Ja : ℂ) * Je) = 1 := by
        rw [mul_comm (Ja : ℂ), ← Complex.ofReal_mul, ← hc, ← Complex.ofReal_mul, inv_mul_cancel₀ c0.ne']; simp
      rw [map_sub, map_smul, smul_sub, sub_add_sub_cancel, smul_sub, smul_smul, smul_smul,
        mul_assoc, this, one_smul]; rfl
    rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 c0.le), inv_mul_le_iff₀ c0]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg Ia.le]
    have := (h3 _).trans (mul_le_mul_of_nonneg_left h1 Ie.le)
    have := mul_le_mul_of_nonneg_left h2 Ia.le
    rw [hc]; nlinarith
theorem ev_lev (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ)
    (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite) {α : H → ℂ} (hα : Continuous α) (hs : HasCompactSupport α)
    {k : H} (hk : ∀ x, α (k⁻¹ * x) = α x) (v g) : ev hσ hα hs (g * k) v = ev hσ hα hs g v := by
  refine (denseRange_jH hσ).induction_on v (isClosed_eq (ev hσ hα hs _).continuous (ev hσ hα hs _).continuous) fun φ => ?_
  rw [ev_j hσ hD hΓ, ev_j hσ hD hΓ, WhittakerL2Bounds.conv, WhittakerL2Bounds.conv,
    ← integral_mul_left_eq_self (fun x => α x * φ.1 (g * k * id x)) k⁻¹]
  simp only [hk, id, mul_assoc, mul_inv_cancel_left]
end EisensteinContinuation.N
end
end
