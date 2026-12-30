import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.KernelVectors

open MeasureTheory Topology Filter
open scoped ComplexConjugate ENNReal InnerProductSpace Classical Pointwise

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
variable {G Λ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LocallyCompactBorelGroup G] [Group Λ] [Countable Λ]
  {j : Λ →* G} {m : Measure G} {D : Set G} {h : G → ℂ}

theorem Rep.sum {H : Type} {u : H → Lp ℂ 2 (m.restrict D)} {f : H → G → ℂ} (hu : ∀ y, Rep j (u y) (f y)) (B : H →₀ ℂ) :
    Rep j (B.sum fun y c => c • u y) fun x => B.sum fun y c => c * f y x := by
  refine ⟨Finset.measurable_sum _ fun y _ => (hu y).1.const_mul _, fun γ g => by simp [(hu _).2.1], ?_⟩
  unfold Finsupp.sum
  induction B.support using Finset.induction with
  | empty => exact Lp.coeFn_zero _ _ _
  | insert y s hy ih =>
    simp only [Finset.sum_insert hy]
    filter_upwards [Lp.coeFn_add (B y • u y) (∑ z ∈ s, B z • u z), Lp.coeFn_smul (B y) (u y), (hu y).2.2, ih] with x e1 e2 e3 e4
    rw [e1, Pi.add_apply, e2, e4, Pi.smul_apply, e3, smul_eq_mul]

theorem exists_proj {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : H → V →L[ℂ] V) (𝔅 : Set (H →₀ ℂ)) :
    ∃ E : V →L[ℂ] V, IsStarProjection E ∧ (∀ w, E w = w ↔ ∀ B ∈ 𝔅, (B.sum fun y c => c • ρ y w) = 0) ∧
      (∀ v, E (E v) = E v) ∧ ∀ v w, ⟪v, E w⟫_ℂ = ⟪E v, w⟫_ℂ := by
  let U : Submodule ℂ V := ⨅ B : 𝔅, (B.1.sum fun y c => c • ρ y).ker
  have hU : IsClosed (U : Set V) := by
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun B => ContinuousLinearMap.isClosed_ker _
  have := hU.completeSpace_coe
  refine ⟨U.starProjection, isStarProjection_starProjection, fun w => ?_,
    fun v => Submodule.starProjection_eq_self_iff.2 (U.starProjection_apply_mem v), fun v w => (U.inner_starProjection_left_eq_right v w).symm⟩
  simp [Submodule.starProjection_eq_self_iff, U, Finsupp.sum]

theorem Side.coef {G₀ H : Type} [Group G₀] [Group H] {ι₀ : H →* G₀} {ι : H →* G} {φ : G₀ → ℂ} (hs : Side j m D h) (sp : Splits ι₀ φ ι h)
    {ρ : G →* (Lp ℂ 2 (m.restrict D) →L[ℂ] Lp ℂ 2 (m.restrict D))} (hρ : ∀ y u f, Rep j u f → Rep j (ρ y u) fun x => f (x * y))
    {K : G → Lp ℂ 2 (m.restrict D)} {C : ℝ} (k1 : Continuous K) (k2 : ∀ x, ‖K x‖ ≤ C) (k3 : ∀ x, Rep j (K x) (ker j h x))
    {u : Lp ℂ 2 (m.restrict D)} (hu : ∀ B, Kills ι₀ B φ → (B.sum fun y c => c • ρ (ι y) u) = 0) :
    Auto j (⟪K ·, u⟫_ℂ) ∧ Typed h (⟪K ·, u⟫_ℂ) ∧ Like ι₀ φ ι (⟪K ·, u⟫_ℂ) := by
  obtain ⟨_, _⟩ := hs.haar
  obtain ⟨f, hf⟩ := hs.exact.rep u
  have pr := fun x => hs.pair (k3 x) hf
  refine ⟨⟨by fun_prop, ⟨C * ‖u‖, fun g => (norm_inner_le_norm _ _).trans (by gcongr; exact k2 g)⟩, fun γ g => ?_⟩,
    fun κ c hc g => ?_, fun B hB => ?_⟩
  · simp only [(pr _).2, mul_assoc, hf.2.1]
  · simp only [(pr _).2]
    rw [← integral_mul_left_eq_self _ κ⁻¹, ← integral_const_mul]
    simp [hc, mul_assoc]
  have a1 : ∀ B, Kills ι₀ B φ → ∀ᵐ g ∂m, (B.sum fun y c => c * f (g * ι y)) = 0 := fun B hB => by
    have r := Rep.sum (fun y => hρ (ι y) u f hf) B
    rw [hu B hB] at r
    exact hs.exact.unfold.2.2.2 _ (fun γ x => by simp only [mul_assoc, hf.2.1]) (r.2.2.symm.trans (Lp.coeFn_zero _ _ _))
  have a2 : ∀ t, ∀ᵐ g ∂m, (B.sum fun y c => c * (h t * f (g * ι y * t))) = 0 := fun t => by
    by_cases ht : h t = 0
    · simp [ht]
    obtain ⟨a, κ, rfl, hκ, ha⟩ := sp t ht
    have := a1 (B.equivMapDomain (MulAut.conj κ⁻¹).toEquiv) fun g => by
      simpa [Finsupp.sum_equivMapDomain, ← mul_assoc, hκ] using hB (g * (ι₀ κ)⁻¹)
    filter_upwards [(measurePreserving_mul_right m (a * ι κ)).quasiMeasurePreserving.ae this] with g hg
    rw [Finsupp.sum_equivMapDomain] at hg
    rw [← mul_zero (h (a * ι κ)), ← hg, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun y _ => ?_
    simp [mul_assoc, mul_left_comm, (ha y).left_comm]
  have hh := hs.cont.1.measurable
  have hf1 := hf.1
  have a3 := (Measure.ae_ae_comm (μ := m) (ν := m) (p := fun t g => (B.sum fun y c => c * (h t * f (g * ι y * t))) = 0)
    (measurableSet_eq_fun (Finset.measurable_sum _ fun y _ => by fun_prop) measurable_const)).1 (.of_forall a2)
  refine congrFun (Measure.eq_of_ae_eq (μ := m) (a3.mono fun g hg => ?_) (continuous_finsetSum _ fun y _ => by fun_prop) continuous_zero)
  simp only [(pr _).2, ← integral_const_mul, Finsupp.sum]
  rw [← integral_finsetSum _ fun y _ => (pr _).1.const_mul _]
  exact integral_eq_zero_of_ae hg

theorem Side.trace_eq (hs : Side j m D h)
    {ρ : G →* (Lp ℂ 2 (m.restrict D) →L[ℂ] Lp ℂ 2 (m.restrict D))} (r1 : ∀ y, star (ρ y) = ρ y⁻¹)
    (hρ : ∀ y u f, Rep j u f → Rep j (ρ y u) fun x => f (x * y))
    {K : G → Lp ℂ 2 (m.restrict D)} {C : ℝ} (k2 : ∀ x, ‖K x‖ ≤ C) (k3 : ∀ x, Rep j (K x) (ker j h x)) (P : G) :
    (∀ x, ‖ρ P⁻¹ (K x)‖ ≤ C) ∧ ∀ y, ∫ x in D, ⟪ρ P⁻¹ (K x), ρ y (K x)⟫_ℂ ∂m = trace j m D h (P * y) := by
  have e : ∀ u v y, ⟪ρ P⁻¹ u, ρ y v⟫_ℂ = ⟪u, ρ (P * y) v⟫_ℂ := fun u v y => by
    rw [← r1, map_mul]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  refine ⟨fun x => le_trans (le_of_eq ?_) (k2 x), fun y => ?_⟩
  · rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), e, norm_eq_sqrt_re_inner (𝕜 := ℂ) (K x), mul_inv_cancel, map_one]
    rfl
  · simp only [e, (hs.pair (k3 _) (hρ _ _ _ (k3 _))).2, trace]

theorem s_spec : CyclicSubspaceProjection → St_spec := by
  intro erg G G' Λ Λ' _ _ _ _ _ _ _ _ _ _ _ _ j j' m D H _ ι ι' m' D' h h' P P' φ ζ hs hs' sp sp' hP hφ ⟨g, hg⟩ hζ hw tr
  obtain ⟨_, _⟩ := hs.haar
  obtain ⟨_, _⟩ := hs'.haar
  have : IsFiniteMeasure (m.restrict D) := isFiniteMeasure_restrict.2 hs.fin
  have : IsFiniteMeasure (m'.restrict D') := isFiniteMeasure_restrict.2 hs'.fin
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  obtain ⟨ρ, r1, r2⟩ := hs.exact.rho (m := m)
  obtain ⟨ρ', r1', r2'⟩ := hs'.exact.rho (m := m')
  obtain ⟨K, C, k1, k2, k3⟩ := hs.vec
  obtain ⟨K', C', k1', k2', k3'⟩ := hs'.vec
  obtain ⟨E, e1, e2, e3, e4⟩ := exists_proj (ρ.comp ι) {B | Kills ι B φ}
  obtain ⟨E', e1', e2', e3', e4'⟩ := exists_proj (ρ'.comp ι') {B | Kills ι B φ}
  obtain ⟨t1, t2⟩ := hs.trace_eq r1 r2 k2 k3 P
  obtain ⟨t1', t2'⟩ := hs'.trace_eq r1' r2' k2' k3' P'
  have main := erg _ _ H G G' (m.restrict D) (m'.restrict D') (ρ.comp ι) (ρ'.comp ι') K (fun x => ρ P⁻¹ (K x)) K' (fun x => ρ' P'⁻¹ (K' x))
    (max C C') _ E E' (fun y => by simp [r1, r1']) k1.aestronglyMeasurable (Continuous.aestronglyMeasurable (by fun_prop))
    k1'.aestronglyMeasurable (Continuous.aestronglyMeasurable (by fun_prop))
    (fun x => ⟨le_max_of_le_left (k2 x), le_max_of_le_left (t1 x)⟩) (fun x => ⟨le_max_of_le_right (k2' x), le_max_of_le_right (t1' x)⟩)
    e1 e1' e2 e2' fun y => (t2 _).trans ((tr y).trans (t2' _).symm)
  by_contra hn
  have z' : ∀ x, E' (K' x) = 0 := fun x => by
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← e4', e3']
    by_contra h0
    exact hn ⟨_, fun e => h0 (congrFun e x), hs'.coef sp' r2' k1' k2' k3' ((e2' _).1 (e3' (K' x)))⟩
  have v : ∀ x, ⟪ρ P⁻¹ (K x), E (K x)⟫_ℂ = ζ * ((‖E (K x)‖ ^ 2 : ℝ) : ℂ) := fun x => by
    obtain ⟨c1, c2, c3⟩ := hs.coef sp r2 k1 k2 k3 ((e2 _).1 (e3 (K x)))
    have : ρ P⁻¹ (K x) = K (x * P) := by
      refine (r2 _ _ _ (k3 x)).ext ?_
      convert k3 (x * P) using 2 with y
      exact tsum_congr fun γ => by rw [← hP ((x * P)⁻¹ * j γ * y)]; simp [mul_assoc]
    rw [this, hw _ c1 c2 c3 x, ← e3, e4, inner_self_eq_norm_sq_to_K, e3]
    simp
  simp only [z', v, inner_zero_right, integral_zero, integral_const_mul, integral_complex_ofReal, mul_eq_zero, hζ, false_or,
    Complex.ofReal_eq_zero] at main
  have cn : Continuous fun x => ‖E (K x)‖ ^ 2 := by fun_prop
  rw [integral_eq_zero_iff_of_nonneg (fun x => by positivity) (.of_bound cn.aestronglyMeasurable ((‖E‖ * C) ^ 2) (.of_forall fun x => by
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact E.le_opNorm_of_le (k2 x)))] at main
  have ki : ∀ γ x, K (j γ * x) = K x := fun γ x => (k3 _).ext (by rw [funext (ker_left γ x)]; exact k3 x)
  have z : E (K g) = 0 := by
    simpa using congrFun (Measure.eq_of_ae_eq (hs.exact.unfold.2.2.2 _ (fun γ x => by simp [ki]) main) cn continuous_zero) g
  obtain ⟨p1, ⟨M, p2⟩, p3⟩ := hφ
  have hm : MemLp φ 2 (m.restrict D) := .of_bound p1.aestronglyMeasurable M (.of_forall p2)
  have rφ : Rep j (hm.toLp φ) φ := ⟨p1.measurable, p3, hm.coeFn_toLp⟩
  have eφ : E (hm.toLp φ) = hm.toLp φ := (e2 _).2 fun B hB =>
    Lp.ext ((Rep.sum (fun y => r2 (ι y) _ _ rφ) B).2.2.trans (.trans (.of_forall hB) (Lp.coeFn_zero _ _ _).symm))
  exact hg (by rw [← (hs.pair (k3 g) rφ).2, ← eφ, e4, z, inner_zero_left])

end GeneralLinearForms.JacquetLanglandsSteinberg
