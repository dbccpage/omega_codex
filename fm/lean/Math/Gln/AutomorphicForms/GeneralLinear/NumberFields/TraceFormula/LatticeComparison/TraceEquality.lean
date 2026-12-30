import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.QuotientMeasure

open MeasureTheory Pointwise
open scoped ComplexConjugate ENNReal NNReal Classical

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
variable {G G' Λ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LocallyCompactBorelGroup G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LocallyCompactBorelGroup G']
  [Group Λ] [Countable Λ]

theorem side_cpt {j : Λ →* G} (d : Disc j) {K D : Set G} (hK : IsCompact K) (cov : ∀ x, ∃ δ, j δ * x ∈ K) (sub : D ⊆ K) (ex : Exact j D)
    {m : Measure G} (hm : m.IsHaarMeasure ∧ m.IsMulRightInvariant) {h : G → ℂ} (c : Continuous h) (s : HasCompactSupport h) : Side j m D h := by
  have := hm.1
  have f : m D ≠ ⊤ := ((measure_mono sub).trans_lt hK.measure_lt_top).ne
  obtain ⟨C, hC⟩ := c.bounded_above_of_compact_support s
  obtain ⟨C', hC'⟩ := sum_bdd d hK s.isCompact hC fun _ => image_eq_zero_of_notMem_tsupport
  refine ⟨hm, ex, d, f, ⟨c, s⟩, (C' * m D ^ (2 : ℝ≥0∞).toReal⁻¹).toNNReal, fun x => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg (by simp) f)), ← Measure.restrict_apply_univ]
  refine eLpNorm_le_of_ae_nnnorm_bound (Measurable.tsum fun γ => Continuous.measurable (by fun_prop)).aestronglyMeasurable
    (ae_restrict_of_forall_mem ex.1 fun y hy => ENNReal.coe_le_coe.1 ?_)
  obtain ⟨δ, hδ⟩ := cov x
  refine ((enorm_tsum_le_tsum_enorm (f := fun γ => conj (h (x⁻¹ * j γ * y)))).trans_eq ?_).trans (hC' _ hδ y (sub hy))
  rw [← (Equiv.mulLeft δ).tsum_eq fun γ => ‖h ((j δ * x)⁻¹ * j γ * y)‖ₑ]
  simp [mul_assoc]

theorem cor_lift {ν : G →* G'} {G₁ : Subgroup G} (o : Over ν G₁) (m : Measure G) {h : G' → ℂ} (c : Continuous h) {p : G} (hp : p ∈ G₁) (t : G) :
    cor m (lift ν G₁ h) p t = lift ν G₁ (cor ((m.restrict G₁).map ν) h (ν p)) t := by
  by_cases ht : t ∈ G₁
  · rw [lift, ite_eq_left ht, cor, cor, integral_map o.cont.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      ← integral_indicator o.opn.measurableSet]
    congr 1; ext g
    by_cases hg : g ∈ G₁ <;> simp [lift, hg, mul_mem, ht, hp]
  · rw [lift, ite_eq_right ht]
    by_contra n
    obtain ⟨g, a, b⟩ := cor_ne n
    have hg : g ∈ G₁ := by_contra fun hg => a (ite_eq_right hg)
    exact b (ite_eq_right (by rwa [G₁.mul_mem_cancel_right hp, G₁.mul_mem_cancel_right hg]))

theorem cor_meas (m : Measure G) [m.IsHaarMeasure] {h : G → ℂ} (c : Continuous h) (p : G) : Measurable (cor m h p) :=
  (StronglyMeasurable.integral_prod_right (f := fun t g => h g * conj (h (t * g * p)))
    (Continuous.stronglyMeasurable (by fun_prop))).measurable

omit [Countable Λ] in
theorem cor_fin {j : Λ →* G} (d : Disc j) {K D : Set G} (hK : IsCompact K) (sub : D ⊆ K) (m : Measure G) [m.IsHaarMeasure] {h : G → ℂ}
    (c : Continuous h) (s : HasCompactSupport h) (p : G) : ∫⁻ x in D, ∑' γ, ‖cor m h p (x⁻¹ * j γ * x)‖ₑ ∂m ≠ ⊤ := by
  obtain ⟨C, hC⟩ := c.bounded_above_of_compact_support s
  obtain ⟨C', hC'⟩ := sum_bdd d hK ((s.isCompact.mul (isCompact_singleton (x := p⁻¹))).mul s.isCompact.inv) (F := cor m h p)
    (C := ∫ g, ‖h g‖ * C ∂m) (fun t => norm_integral_le_of_norm_le ((c.integrable_of_hasCompactSupport s).norm.mul_const C)
      (.of_forall fun g => by simpa using mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))) fun t ht => by_contra fun n => ht <| by
      obtain ⟨g, a, b⟩ := cor_ne n
      have := Set.mul_mem_mul (Set.mul_mem_mul (subset_tsupport _ b) (Set.mem_singleton p⁻¹)) (Set.inv_mem_inv.2 (subset_tsupport _ a))
      rwa [mul_inv_cancel_right, mul_inv_cancel_right] at this
  refine (((lintegral_mono_set sub).trans (setLIntegral_mono' hK.measurableSet fun x hx => hC' x hx x hx)).trans_lt ?_).ne
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hK.measure_lt_top

theorem s_abs : St_spec → St_geo → St_abs := by
  intro spec geo G G' Λ Λ' _ _ _ _ _ _ _ _ _ _ _ _ j j' m D ν G₁ H U h P φ ζ o mt hH hP cP sd c s inj d ⟨K, hK, cov⟩ hU sp au nz hζ ev
  have := sd.haar.1
  have := sd.haar.2
  have hm := haar_map o m
  have := hm.1
  obtain ⟨D', sub, ex⟩ := exact_in inj d hK cov
  refine spec G G' Λ Λ' j j' m D H H.subtype (ν.comp H.subtype) _ D' _ h P (ν P) φ ζ sd (side_cpt d hK cov sub ex hm c s) sp (fun y hy => ?_)
    (fun y => ?_) au nz hζ ev fun y => ?_
  · obtain ⟨x, hx, rfl⟩ := o.onto y
    obtain ⟨a, κ, e, f, cm⟩ := sp x (by rwa [lift, ite_eq_left hx])
    exact ⟨ν a, κ, by rw [e, map_mul]; rfl, f, fun b => (cm b).map ν⟩
  · simp [lift, G₁.mul_mem_cancel_left hP, G₁.mul_mem_cancel_right (inv_mem hP), (cP (ν y)).eq]
  · have hp : P * H.subtype y ∈ G₁ := mul_mem hP (hH y.2)
    rw [MonoidHom.comp_apply, ← map_mul, trace_eq sd.disc m D sd.cont.1 sd.cont.2, trace_eq d _ D' c s]
    refine transfer _ _ (fun γ => (cor_meas m sd.cont.1 _).comp (by fun_prop)) (fun δ => (cor_meas _ c _).comp (by fun_prop))
      (cor_fin d hK sub _ c s _) fun k mk k0 => ?_
    refine Eq.trans ?_ (geo G G' Λ Λ' j j' m D ν G₁ U D' _ sd.haar.1 o mt sd.exact ex (mk.comp (cor_meas _ c _)) fun t ht => ?_)
    · simp only [cor_lift o m c hp, lift, apply_ite k, k0, Function.comp]
    · obtain ⟨g, a, b⟩ := cor_ne fun n => ht (by rw [Function.comp, n, k0])
      exact hU t g y y.2 a b

end GeneralLinearForms.JacquetLanglandsSteinberg
