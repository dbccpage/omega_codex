import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part01
namespace ComplementsTheory
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped RestrictedProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace TA
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F]
local instance countF : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.TA.countF
local instance countPl : Countable (Pl F) := by
  have h := (summable_residueCard_rpow_neg (F := F) one_lt_two).countable_support
  rw [← Set.countable_univ_iff]
  exact h.mono fun v _ => (Real.rpow_pos_of_pos (residueCard_pos v) _).ne'
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.TA.countPl
theorem int_coe (v : Pl F) : (v.adicCompletionIntegers F : Set (LocalCompletion₂ F v)) = {x | ‖x‖ ≤ 1} :=
  Set.ext mem_int_iff
theorem exists_small (v : Pl F) (B : ℝ) : ∃ d : 𝓞 F, d ≠ 0 ∧ ‖toV v (d : F)‖ * B ≤ 1 := by
  obtain ⟨a, ha, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have h1 := (norm_toCompletion_lt_one_iff (v := v) a).2 ha
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h1).mul_const B
  rw [zero_mul] at this
  obtain ⟨k, hk⟩ := (this.eventually (ge_mem_nhds one_pos)).exists
  exact ⟨a ^ k, pow_ne_zero _ h0, by simpa using hk⟩
end TA
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped RestrictedProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace TA
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem inv_residueCard_pos (v : Pl F) : 0 < (residueCardReal v)⁻¹ := inv_pos.2 (residueCard_pos v)
theorem inv_residueCard_lt_one (v : Pl F) : (residueCardReal v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_residueCard₄ v)
end TA
end
end
section
open NumberField IsDedekindDomain MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace TA
open AdelicSymplecticBasics
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [MeasurableSpace H] [BorelSpace H]
variable [SecondCountableTopology H]
theorem haar_eq_smul (μ ν : Measure H) [μ.IsHaarMeasure] [ν.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ μ = c • ν :=
  ⟨_, (haarScalarFactor_pos_of_isHaarMeasure μ ν).ne', isMulLeftInvariant_eq_smul μ ν⟩
theorem haar_unique (μ ν : Measure H) [μ.IsHaarMeasure] [ν.IsHaarMeasure] {B : Set H}
    (h : μ B = ν B) (h0 : ν B ≠ 0) (h1 : ν B ≠ ⊤) : μ = ν := by
  obtain ⟨c, -, rfl⟩ := haar_eq_smul μ ν
  have : (c : ℝ≥0∞) * ν B = 1 * ν B := by simpa using h
  rw [ENNReal.mul_left_inj h0 h1, ENNReal.coe_eq_one] at this
  simp [this]
theorem haar_right_of_set (μ : Measure H) [μ.IsHaarMeasure] {B : Set H} (hB : MeasurableSet B)
    (h0 : μ B ≠ 0) (h1 : μ B ≠ ⊤) {k : H} (hk : μ ((· * k) ⁻¹' B) = μ B) : μ.map (· * k) = μ :=
  haar_unique _ _ (by rw [map_apply (measurable_mul_const k) hB, hk]) h0 h1
theorem haar_right_of_mem (μ : Measure H) [μ.IsHaarMeasure] {K : Subgroup H}
    (hc : IsCompact (K : Set H)) (ho : IsOpen (K : Set H)) {k : H} (hk : k ∈ K) :
    μ.map (· * k) = μ := by
  refine haar_right_of_set μ ho.measurableSet (ho.measure_ne_zero μ ⟨1, K.one_mem⟩)
    hc.measure_lt_top.ne ?_
  congr 1; ext x; exact K.mul_mem_cancel_right hk
local instance haar_right_compact [CompactSpace H] (μ : Measure H) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant :=
  ⟨fun k => haar_right_of_mem μ (K := ⊤) isCompact_univ isOpen_univ (Subgroup.mem_top k)⟩
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.TA.haar_right_compact
theorem haar_inv_of_right (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    μ.IsInvInvariant := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : H)
  have hB : K ∩ K⁻¹ ∈ 𝓝 (1 : H) := inter_mem hK1 (inv_mem_nhds_one H hK1)
  have hU : IsOpen (interior (K ∩ K⁻¹)) := isOpen_interior
  have : μ.inv.IsHaarMeasure := by
    have : IsFiniteMeasureOnCompacts μ.inv := ⟨fun K hK => by
      rw [inv_apply]; exact hK.inv.measure_lt_top⟩
    exact {}
  refine ⟨haar_unique _ _ (B := interior (K ∩ K⁻¹)) ?_
    (hU.measure_ne_zero μ ⟨1, mem_interior_iff_mem_nhds.2 hB⟩)
    ((measure_mono (interior_subset.trans Set.inter_subset_left)).trans_lt hK.measure_lt_top).ne⟩
  rw [inv_apply]; congr 1
  have := (Homeomorph.inv H).preimage_interior (K ∩ K⁻¹)
  simpa [Set.inter_comm] using this
local instance haar_inv_compact [CompactSpace H] (μ : Measure H) [μ.IsHaarMeasure] : μ.IsInvInvariant :=
  haar_inv_of_right μ
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.TA.haar_inv_compact
end gen
section add
variable {H : Type} [AddGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
variable [SecondCountableTopology H]
theorem addHaar_eq_smul (μ ν : Measure H) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ μ = c • ν :=
  ⟨_, (addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν).ne', isAddLeftInvariant_eq_smul μ ν⟩
end add
end TA
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace TA
open AdelicSymplecticBasics
section gen
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) [μ.IsAddHaarMeasure]
theorem map_eq_of_set (e : V ≃+ V) (he : Continuous e) (he' : Continuous e.symm) {B : Set V}
    (hB : MeasurableSet B) (h0 : μ B ≠ 0) (h1 : μ B ≠ ⊤) {c : ℝ≥0∞} (h : μ (e ⁻¹' B) = c * μ B) :
    μ.map e = c • μ := by
  have := e.isAddHaarMeasure_map μ he he'
  obtain ⟨c', -, e'⟩ := addHaar_eq_smul (μ.map e) μ
  have h2 : (c' : ℝ≥0∞) * μ B = c * μ B := by
    rw [← h, ← map_apply he.measurable hB, e']; simp
  rw [e', ← (ENNReal.mul_left_inj h0 h1).1 h2, ENNReal.smul_def]
theorem integral_of_map {V : Type} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} (e : V ≃ₜ V) {c : ℝ} (hc : 0 ≤ c) (h : μ.map e = ENNReal.ofReal c • μ)
    (f : V → ℂ) : ∫ x, f (e x) ∂μ = c * ∫ x, f x ∂μ := by
  rw [← e.measurableEmbedding.integral_map, h, integral_smul_measure, ENNReal.toReal_ofReal hc,
    Complex.real_smul]
end gen
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem meas_ball {E : Type*} [SeminormedAddGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (r : ℝ) : MeasurableSet {x : E | ‖x‖ ≤ r} :=
  (isClosed_le continuous_norm continuous_const).measurableSet
theorem haar_unitBall_eq_residueCard_mul (μ : Measure (LocalCompletion₂ F v)) [μ.IsAddHaarMeasure] :
    μ {x | ‖x‖ ≤ 1} = ENNReal.ofReal (residueCardReal v) * μ {x | ‖x‖ ≤ (residueCardReal v)⁻¹} := by
  obtain ⟨R, hc, h1, h2, h3⟩ := exists_reps v
  have e : {x : LocalCompletion₂ F v | ‖x‖ ≤ 1} = ⋃ r ∈ R, (fun x => -r + x) ⁻¹' {x | ‖x‖ ≤ (residueCardReal v)⁻¹} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, ← norm_lt_one_iff, neg_add_eq_sub]
    exact ⟨fun h => let ⟨r, a, b⟩ := h3 x h; ⟨r, a, b⟩, fun ⟨r, a, b⟩ => by
      simpa using completion_norm_add_le b.le (h1 r a)⟩
  rw [e, measure_biUnion_finset]
  · simp only [measure_preimage_add, Finset.sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, hc]
  · intro r hr r' hr' hne
    refine Set.disjoint_left.2 fun x a b => hne (h2 r hr r' hr' ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, ← norm_lt_one_iff, neg_add_eq_sub] at a b
    rw [norm_sub_rev] at a
    simpa using completion_norm_add_lt a b
  · exact fun r _ => (meas_ball _).preimage (measurable_const_add _)
theorem haar_ball_residueCard_zpow (μ : Measure (LocalCompletion₂ F v)) [μ.IsAddHaarMeasure] (k : ℤ) :
    μ {x | ‖x‖ ≤ residueCardReal v ^ k} = ENNReal.ofReal (residueCardReal v ^ k) * μ {x | ‖x‖ ≤ 1} := by
  have q := residueCard_pos v
  have step : ∀ k : ℤ, μ {x | ‖x‖ ≤ residueCardReal v ^ k} =
      ENNReal.ofReal (residueCardReal v) * μ {x | ‖x‖ ≤ residueCardReal v ^ (k - 1)} := fun k => by
    let e := DistribMulAction.toAddEquiv (LocalCompletion₂ F v) (unif v ^ k)
    have he : Continuous e := continuous_const_smul (unif v ^ k)
    have := e.isAddHaarMeasure_map μ he (continuous_const_smul (unif v ^ k)⁻¹)
    have h := haar_unitBall_eq_residueCard_mul (μ.map e)
    rw [map_apply he.measurable (meas_ball _), map_apply he.measurable (meas_ball _)] at h
    have hn : ∀ x, ‖e x‖ = ‖x‖ / residueCardReal v ^ k := fun x => by
      change ‖(unif v ^ k).val * x‖ = _
      rw [norm_mul, norm_unif_zpow, _root_.zpow_neg, inv_mul_eq_div]
    convert h using 2
    · ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hn, div_le_one (zpow_pos q k)]
    · congr 1; ext x; simp [hn, div_le_iff₀ (zpow_pos q k), zpow_sub_one₀ q.ne', mul_comm]
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [step, add_sub_cancel_right, ih, ← mul_assoc, ← ENNReal.ofReal_mul q.le, zpow_add_one₀ q.ne',
      mul_comm (residueCardReal v)]
  | pred k ih =>
    rw [step] at ih
    rw [← ENNReal.mul_right_inj (a := ENNReal.ofReal (residueCardReal v)) (by simpa) (by simp), ih, ← mul_assoc,
      ← ENNReal.ofReal_mul q.le, zpow_sub_one₀ q.ne']
    congr 2; field_simp
theorem haar_map_mul_left_completion (μ : Measure (LocalCompletion₂ F v)) [μ.IsAddHaarMeasure] {a : LocalCompletion₂ F v} (ha : a ≠ 0) :
    μ.map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • μ := by
  obtain ⟨k, hk⟩ := exists_norm_zpow ha
  refine map_eq_of_set μ (DistribMulAction.toAddEquiv (LocalCompletion₂ F v) (Units.mk0 a ha))
    (continuous_const_smul (Units.mk0 a ha)) (continuous_const_smul (Units.mk0 a ha)⁻¹) (meas_ball 1)
    ((isOpen_int v).measure_ne_zero μ ⟨0, by simp⟩) (isCompact_int v).measure_lt_top.ne ?_
  rw [hk, ← _root_.zpow_neg, ← haar_ball_residueCard_zpow]
  congr 1; ext x
  change ‖a * x‖ ≤ 1 ↔ ‖x‖ ≤ _
  rw [norm_mul, hk, _root_.zpow_neg, ← one_div, le_div_iff₀' (zpow_pos (residueCard_pos v) k)]
theorem integral_comp_mul_left_completion (μ : Measure (LocalCompletion₂ F v)) [μ.IsAddHaarMeasure] {a : LocalCompletion₂ F v} (ha : a ≠ 0)
    (f : LocalCompletion₂ F v → ℂ) : ∫ x, f (a * x) ∂μ = (‖a‖⁻¹ : ℝ) * ∫ x, f x ∂μ :=
  integral_of_map (Homeomorph.mulLeft₀ a ha) (by positivity) (haar_map_mul_left_completion μ ha) f
end TA
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace TA
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
omit [IsTotallyReal F]
local instance infPl : Infinite (Pl F) := by
  by_contra h
  have := not_infinite_iff_finite.1 h
  exact S10.primes_not_summable F Summable.of_finite
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.TA.infPl
end TA
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace TA
namespace StrongApproximation₂
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F]
theorem norm_pow_ideal (v : Pl F) (e : ℕ) : ∀ b ∈ v.asIdeal ^ e, ‖toV v ((b : 𝓞 F) : F)‖ ≤ (residueCardReal v)⁻¹ ^ e := by
  induction e with
  | zero => intro b _; simpa using norm_toCompletion_int_le_one b
  | succ e ih =>
    intro b hb
    rw [pow_succ] at hb
    refine Submodule.mul_induction_on hb (fun m hm k hk => ?_) fun x y hx hy => ?_
    · push_cast
      rw [map_mul, norm_mul, pow_succ]
      exact mul_le_mul (ih m hm) ((norm_lt_one_iff _).1 ((norm_toCompletion_lt_one_iff k).2 hk)) (norm_nonneg _)
        (pow_pos (inv_residueCard_pos v) _).le
    · push_cast
      rw [map_add]; exact completion_norm_add_le hx hy
theorem exists_den (x : (v : Pl F) → LocalCompletion₂ F v) (hx : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ ∀ v, ‖toV v (d : F) * x v‖ ≤ 1 := by
  classical
  choose d hd0 hd using fun v : Pl F => exists_small v ‖x v‖
  let P := Set.Finite.toFinset hx
  refine ⟨∏ v ∈ P, d v, Finset.prod_ne_zero_iff.2 fun v _ => hd0 v, fun v => ?_⟩
  by_cases hv : v ∈ P
  · rw [← Finset.prod_erase_mul P d hv]
    push_cast
    rw [map_mul, norm_mul, norm_mul, mul_assoc]
    refine mul_le_one₀ ?_ (by positivity) (hd v)
    have := norm_toCompletion_int_le_one (v := v) (∏ u ∈ P.erase v, d u)
    push_cast at this; exact this
  · rw [norm_mul]
    exact mul_le_one₀ (norm_toCompletion_int_le_one _) (norm_nonneg _) (by simpa [P] using hv)
theorem strong_approx (x : (v : Pl F) → LocalCompletion₂ F v) (hx : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1)
    (T : Finset (Pl F)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : F, (∀ v ∈ T, ‖x v - toV v q‖ ≤ ε) ∧ ∀ v ∉ T, ‖x v - toV v q‖ ≤ 1 := by
  classical
  obtain ⟨d, d0, hd⟩ := exists_den x hx
  have d0' : (d : F) ≠ 0 := by exact_mod_cast d0
  have dpos (v : Pl F) : 0 < ‖toV v (d : F)‖ := norm_pos_iff.2 ((map_ne_zero _).2 d0')
  have hfin : {v : Pl F | v.asIdeal ∣ Ideal.span {d}}.Finite :=
    Ideal.finite_factors (by simpa using d0)
  let T' := T ∪ hfin.toFinset
  have δpos (v : Pl F) : 0 < min ε 1 * ‖toV v (d : F)‖ := mul_pos (lt_min hε one_pos) (dpos v)
  choose a ha using fun v : Pl F => exists_int_approx (hd v) (δpos v)
  choose e he using fun v : Pl F => exists_pow_lt_of_lt_one (δpos v) (inv_residueCard_lt_one v)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T') (fun v => v.asIdeal) e
    (fun v _ => v.prime) (fun v _ w _ h h' => h (HeightOneSpectrum.ext h')) fun v => a v.1
  have key (v : Pl F) : ‖x v - toV v ((y : F) / d)‖ * ‖toV v (d : F)‖ =
      ‖toV v (d : F) * x v - toV v (y : F)‖ := by
    rw [← norm_mul, sub_mul, ← map_mul, div_mul_cancel₀ _ d0', mul_comm]
  have h1 (v : Pl F) (hv : v ∈ T') : ‖x v - toV v ((y : F) / d)‖ ≤ min ε 1 := by
    refine le_of_mul_le_mul_right ?_ (dpos v)
    rw [key]
    have := (norm_pow_ideal v _ _ (hy v hv)).trans (he v).le
    push_cast at this
    rw [map_sub] at this
    simpa using completion_norm_sub_le (ha v).le this
  refine ⟨y / d, fun v hv => (h1 v (Finset.mem_union_left _ hv)).trans (min_le_left _ _), fun v _ => ?_⟩
  by_cases hv : v ∈ T'
  · exact (h1 v hv).trans (min_le_right _ _)
  · have : ¬ ‖toV v (d : F)‖ < 1 := fun h => hv (Finset.mem_union_right _ (by
      simpa using (norm_toCompletion_lt_one_iff d).1 h))
    have e1 : ‖toV v (d : F)‖ = 1 := le_antisymm (norm_toCompletion_int_le_one d) (not_lt.1 this)
    have := key v
    rw [e1, mul_one] at this
    rw [this]; exact completion_norm_sub_le (hd v) (norm_toCompletion_int_le_one y)
end StrongApproximation₂
end TA
end
end
section
open scoped NumberField Pointwise nonZeroDivisors
open IsDedekindDomain
namespace TB9
def FiniteModPowers {M : Type} [CommGroup M] (r : ℕ) (A : Set M) : Prop :=
  ∃ U : Finset M, ∀ u ∈ A, ∃ u₀ ∈ U, ∃ b : M, u = u₀ * b ^ r
lemma finiteModPowers_of_finite_classes {M ι : Type} [CommGroup M] [Finite ι] {r : ℕ} {A A' : Set M} (R : M → ι → Prop)
    (h1 : ∀ u ∈ A, ∃ i, R u i)
    (h2 : ∀ i u u', u ∈ A → u' ∈ A → R u i → R u' i → ∃ w ∈ A', ∃ b, u = u' * w * b ^ r)
    (h : FiniteModPowers r A') : FiniteModPowers r A := by
  classical
  obtain ⟨U, hU⟩ := h
  have := Fintype.ofFinite ι
  have : ∀ i, ∃ x : M, (∃ u ∈ A, R u i) → x ∈ A ∧ R x i := fun i => by
    by_cases h : ∃ u ∈ A, R u i
    · obtain ⟨u, hu⟩ := h; exact ⟨u, fun _ => hu⟩
    · exact ⟨1, fun h' => (h h').elim⟩
  choose f hf using this
  refine ⟨(Finset.univ ×ˢ U).image fun p => f p.1 * p.2, fun u hu => ?_⟩
  obtain ⟨i, hi⟩ := h1 u hu
  obtain ⟨w, hw, b, e⟩ := h2 i u (f i) hu (hf i ⟨u, hu, hi⟩).1 hi (hf i ⟨u, hu, hi⟩).2
  obtain ⟨u₀, hu₀, c, e'⟩ := hU w hw
  refine ⟨f i * u₀, Finset.mem_image.2 ⟨(i, u₀), by simp [hu₀], rfl⟩, c * b, ?_⟩
  rw [e, e', mul_pow]; simp only [mul_assoc]
variable {k : Fld} [NumberField k]
lemma ord_mul (v : HeightOneSpectrum (𝓞 k)) (a b : kˣ) : ord v (a * b) = ord v a + ord v b := by
  simp only [ord, Units.val_mul, map_mul]
  rw [WithZero.log_mul (by simp) (by simp)]; ring
lemma ord_pow (v : HeightOneSpectrum (𝓞 k)) (a : kˣ) (n : ℕ) : ord v (a ^ n) = n * ord v a := by
  simp [ord, WithZero.log_pow]
lemma ord_inv (v : HeightOneSpectrum (𝓞 k)) (a : kˣ) : ord v a⁻¹ = - ord v a := by
  simp [ord, WithZero.log_inv]
lemma finiteModPowers_units {r : ℕ} (hr : 0 < r) :
    FiniteModPowers r (Set.range (Units.map (algebraMap (𝓞 k) k).toMonoidHom)) := by
  have : Group.FG (𝓞 k)ˣ := Group.fg_iff_monoid_fg.2 inferInstance
  have := Subgroup.finiteIndex_range_powMonoidHom_of_fg (𝓞 k)ˣ hr.ne'
  refine finiteModPowers_of_finite_classes (ι := (𝓞 k)ˣ ⧸ (powMonoidHom r : (𝓞 k)ˣ →* _).range) (A' := {1})
    (fun u i => ∃ e : (𝓞 k)ˣ, Units.map (algebraMap (𝓞 k) k).toMonoidHom e = u ∧ (e : _ ⧸ _) = i)
    ?_ ?_ ⟨{1}, fun u hu => ⟨1, by simp, 1, by simpa using hu⟩⟩
  · rintro _ ⟨e, rfl⟩; exact ⟨_, e, rfl, rfl⟩
  · rintro i _ _ - - ⟨e, rfl, h⟩ ⟨e', rfl, rfl⟩
    obtain ⟨b, hb⟩ := QuotientGroup.eq.1 h.symm
    refine ⟨1, rfl, Units.map (algebraMap (𝓞 k) k).toMonoidHom b, ?_⟩
    rw [← map_pow, mul_one, ← map_mul, show b ^ r = _ from hb]; simp
lemma root_ideal {r : ℕ} (hr : 0 < r) (u : kˣ) (hu : ∀ v, (r : ℤ) ∣ ord v u) :
    ∃ (a : 𝓞 k) (b : kˣ) (I : (Ideal (𝓞 k))⁰), (u : k) * b ^ r = a ∧
      Ideal.span {a} = (I : Ideal (𝓞 k)) ^ r := by
  classical
  obtain ⟨x, y, hy, e⟩ := IsFractionRing.div_surjective (A := 𝓞 k) (u : k)
  have hy0 : (algebraMap (𝓞 k) k y) ≠ 0 := by simpa using nonZeroDivisors.ne_zero hy
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have e2 : (u : k) * (Units.mk0 _ hy0 : kˣ) ^ s.succ = ((x * y ^ s : 𝓞 k) : k) := by
    rw [← e, Units.val_mk0, pow_succ]
    change _ = algebraMap (𝓞 k) k _
    rw [map_mul, map_pow]; field_simp
  have ha : x * y ^ s ≠ 0 := by
    intro h; rw [h] at e2; simp [hy0] at e2
  have hs : (Ideal.span {x * y ^ s} : Ideal (𝓞 k)) ≠ 0 := by simpa using ha
  obtain ⟨J, hJ⟩ := Associates.is_pow_of_dvd_count (k := s.succ) (Associates.mk_ne_zero.2 hs)
    (fun p hp => by
      obtain ⟨p, rfl⟩ := Associates.mk_surjective p
      have hp' := (Associates.irreducible_mk.1 hp).prime
      let v : HeightOneSpectrum (𝓞 k) := ⟨p, Ideal.isPrime_of_prime hp', hp'.ne_zero⟩
      have h1 := (hu v).add (dvd_mul_right _ (ord v (Units.mk0 _ hy0)))
      rw [← ord_pow, ← ord_mul, ord, Units.val_mul, Units.val_pow_eq_pow_val, e2] at h1
      have h2 := v.valuation_of_algebraMap (K := k) (x * y ^ s)
      change _ ∣ - WithZero.log (v.valuation k (algebraMap _ k (x * y ^ s))) at h1
      erw [h2] at h1
      rw [v.intValuation_if_neg ha, WithZero.log_exp, neg_neg] at h1
      exact_mod_cast h1)
  obtain ⟨J, rfl⟩ := Associates.mk_surjective J
  rw [← Associates.mk_pow, Associates.mk_eq_mk_iff_associated, associated_iff_eq] at hJ
  refine ⟨_, _, ⟨J, mem_nonZeroDivisors_of_ne_zero ?_⟩, e2, hJ⟩
  rintro rfl; simp [hJ] at hs
lemma finiteModPowers_of_dvd_ord {r : ℕ} (hr : 0 < r) : FiniteModPowers r {u : kˣ | ∀ v, (r : ℤ) ∣ ord v u} := by
  refine finiteModPowers_of_finite_classes (ι := ClassGroup (𝓞 k))
    (fun u i => ∃ (a : 𝓞 k) (b : kˣ) (I : (Ideal (𝓞 k))⁰), (u : k) * b ^ r = a ∧
      Ideal.span {a} = (I : Ideal (𝓞 k)) ^ r ∧ ClassGroup.mk0 I = i) ?_ ?_ (finiteModPowers_units hr)
  · intro u hu
    obtain ⟨a, b, I, h1, h2⟩ := root_ideal hr u hu
    exact ⟨_, a, b, I, h1, h2, rfl⟩
  · rintro i u u' - - ⟨a, b, I, h1, h2, h3⟩ ⟨a', b', I', h1', h2', rfl⟩
    obtain ⟨x, y, hx, hy, h⟩ := ClassGroup.mk0_eq_mk0_iff.1 h3
    have h4 := congrArg (· ^ r) h
    simp only [mul_pow, ← h2, ← h2', Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_span_singleton] at h4
    obtain ⟨e, he⟩ := h4.symm
    have hx0 : (algebraMap (𝓞 k) k x) ≠ 0 := by simpa using hx
    have hy0 : (algebraMap (𝓞 k) k y) ≠ 0 := by simpa using hy
    refine ⟨_, ⟨e, rfl⟩, Units.mk0 _ hy0 * b' / (Units.mk0 _ hx0 * b), Units.ext ?_⟩
    have he' := congrArg (algebraMap (𝓞 k) k) he
    simp only [map_mul, map_pow] at he'
    change _ = algebraMap (𝓞 k) k a at h1
    change _ = algebraMap (𝓞 k) k a' at h1'
    rw [← h1, ← h1'] at he'
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, Units.val_mk0,
      Units.coe_map, div_pow, mul_pow]
    have := b.ne_zero
    field_simp
    change _ = _ * algebraMap (𝓞 k) k e * _ * _
    linear_combination -he'
theorem vFinite : VFinite := by
  intro k _ r hr P
  have : NeZero r := ⟨hr.ne'⟩
  refine finiteModPowers_of_finite_classes (A := {u : kˣ | ∀ v ∉ P, (r : ℤ) ∣ ord v u}) (ι := P → ZMod r)
    (fun u i => (fun v : P => (ord v.1 u : ZMod r)) = i) (fun u _ => ⟨_, rfl⟩) ?_ (finiteModPowers_of_dvd_ord hr)
  rintro i u u' hu hu' h rfl
  refine ⟨u'⁻¹ * u, fun v => ?_, 1, by simp⟩
  rw [ord_mul, ord_inv]
  by_cases hv : v ∈ P
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := congrFun h ⟨v, hv⟩
    simp only at this
    push_cast; rw [this]; ring
  · exact (hu' v hv).neg_right.add (hu v hv)
end TB9
end
section
open scoped NumberField Pointwise
open IsDedekindDomain
namespace TB9
lemma exists_t (hC : Chebotarev) {k N : Fld} [NumberField k] [FiniteDimensional ℚ N] (hN : k ≤ N)
    (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (y : Qb) :
    ∃ Q : Ideal AlgebraicIntegers₂, Q.IsMaximal ∧ (∀ p ∈ B, (p : AlgebraicIntegers₂) ∉ Q) ∧ SplitAt Q k N ∧
      (y ∉ N → ∃ φ ∈ Dec Q ⊓ Gal k, φ y ≠ y) := by
  have := fd_adjoin y
  obtain ⟨N', hf, hle, hn⟩ := exists_normal (N ⊔ IntermediateField.adjoin ℚ {y})
  obtain ⟨g, hg, hgy⟩ : ∃ g ∈ Gal N, y ∉ N → g y ≠ y := by
    by_cases h : y ∈ N
    · exact ⟨1, one_mem _, fun h' => (h' h).elim⟩
    · by_contra! hc
      exact h (mem_of_fixed fun g hg => (hc g hg).2)
  have h1 : N ≤ N' := le_sup_left.trans hle
  obtain ⟨Q, hQ, hQB, hI, φ, hφ, hφg⟩ := hC k N' hf ⟨hN.trans h1, fun g _ h hh => hn g h hh⟩ g
    (Gal_anti hN hg) B hB
  have hφN : φ ∈ Gal N := by
    simpa using mul_mem hg (inv_mem (Gal_anti h1 hφg))
  refine ⟨Q, hQ, hQB, fun d hd => ?_, fun hy => ⟨φ, ⟨frob_Dec hφ, hφ.1⟩, fun e => hgy hy ?_⟩⟩
  · obtain ⟨j, i, hi, n, hn, rfl⟩ := cyc N hN hφ hd.2 hd.1
    exact mul_mem (mul_mem (pow_mem hφN j) (Gal_anti h1 (hI hi))) hn
  · have := mem_Gal_adjoin.1 (Gal_anti (le_sup_right.trans hle) hφg)
    rw [← e]; conv_rhs => rw [← this, ← AlgEquiv.mul_apply, mul_inv_cancel_left]
    rw [e]
lemma exists_over {k : Fld} [NumberField k] (v : HeightOneSpectrum (𝓞 k)) :
    ∃ (P : Ideal AlgebraicIntegers₂) (_ : P.IsMaximal), placeUnderMaximalIdeal₂ k P = v := by
  have := v.isMaximal
  obtain ⟨P, hP, h⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := AlgebraicIntegers₂) v.asIdeal
  exact ⟨P, hP, HeightOneSpectrum.ext h.over.symm⟩
end TB9
end
section
open scoped NumberField Pointwise
open IsDedekindDomain
namespace TB9
lemma relfinrank_eq {F L : Fld} [FiniteDimensional ℚ L] (h : F ≤ L) :
    F.relfinrank L = (Gal L).relIndex (Gal F) ∧ F.relfinrank L ≠ 0 := by
  have h1 := IntermediateField.finrank_bot_mul_relfinrank h
  have h0 : Module.finrank ℚ L ≠ 0 := Module.finrank_pos.ne'
  have h2 := Subgroup.relIndex_mul_index (Gal_anti h)
  rw [Gal, Gal, ← IntermediateField.finrank_eq_fixingSubgroup_index,
    ← IntermediateField.finrank_eq_fixingSubgroup_index, ← h1, mul_comm] at h2
  rw [← h1] at h0
  exact ⟨(Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero_iff.1 h0).1) h2).symm,
    (mul_ne_zero_iff.1 h0).2⟩
end TB9
end
section
open scoped NumberField Pointwise
open IsDedekindDomain
namespace TB9
def GaloisAlgebraFixingSubgroup (K : Type) [Field K] [Algebra K Qb] : Subgroup G where
  carrier := {g | ∀ x : K, g (algebraMap K Qb x) = algebraMap K Qb x}
  mul_mem' ha hb x := by rw [AlgEquiv.mul_apply, hb, ha]
  one_mem' _ := rfl
  inv_mem' {g} hg x := by
    conv_lhs => rw [← hg x, ← AlgEquiv.mul_apply, inv_mul_cancel]
    rfl
section
variable (K N : Type) [Field K] [Field N] [NumberField K] [NumberField N] [Algebra K N]
  [Algebra K Qb] [Algebra N Qb] [IsScalarTower K N Qb]
omit [NumberField K] [NumberField N] in
lemma galoisAlgebraFixingSubgroup_le : GaloisAlgebraFixingSubgroup N ≤ GaloisAlgebraFixingSubgroup K := fun g hg x => by
  rw [IsScalarTower.algebraMap_apply K N Qb, hg]
noncomputable def toK : GaloisAlgebraFixingSubgroup K →* (Qb ≃ₐ[K] Qb) where
  toFun g := AlgEquiv.ofRingEquiv (f := g.1.toRingEquiv) g.2
  map_one' := rfl
  map_mul' _ _ := rfl
lemma exists_fld : ∃ N₀ : Fld, Gal N₀ = GaloisAlgebraFixingSubgroup N ∧
    (∀ a : 𝓞 N₀, ∃ b : 𝓞 N, algebraMap _ AlgebraicIntegers₂ a = algebraMap _ AlgebraicIntegers₂ b) ∧
    ∀ b : 𝓞 N, ∃ a : 𝓞 N₀, algebraMap _ AlgebraicIntegers₂ a = algebraMap _ AlgebraicIntegers₂ b := by
  let f : N →ₐ[ℚ] Qb := (algebraMap N Qb).toRatAlgHom
  refine ⟨f.fieldRange, ?_, fun a => ?_, fun b => exists_alg _ ⟨b, rfl⟩⟩
  · ext g; rw [mem_Gal]
    exact ⟨fun h x => h _ ⟨x, rfl⟩, fun h _ ⟨x, e⟩ => e ▸ h x⟩
  · obtain ⟨x, hx⟩ := (a : f.fieldRange).2
    have hi : IsIntegral ℤ x := by
      rw [← isIntegral_algHom_iff (f.restrictScalars ℤ) f.injective]
      exact (show f x = _ from hx) ▸ (algebraMap _ AlgebraicIntegers₂ a).2
    exact ⟨⟨x, hi⟩, NumberField.RingOfIntegers.ext hx.symm⟩
lemma cards [IsGalois K N] (P : Ideal AlgebraicIntegers₂) [P.IsMaximal] :
    (P.under (𝓞 N)).ramificationIdx (𝓞 K) = (GaloisAlgebraFixingSubgroup N).relIndex (Ine P ⊓ GaloisAlgebraFixingSubgroup K) ∧
    (P.under (𝓞 N)).ramificationIdx (𝓞 K) * (P.under (𝓞 N)).inertiaDeg (𝓞 K) =
      (GaloisAlgebraFixingSubgroup N).relIndex (Dec P ⊓ GaloisAlgebraFixingSubgroup K) := by
  have : IsGalois K Qb := IsGalois.tower_top_of_isGalois ℚ K Qb
  obtain ⟨N₀, hN, h1, h2⟩ := exists_fld N
  let ρ : GaloisAlgebraFixingSubgroup K →* (N ≃ₐ[K] N) := (AlgEquiv.restrictNormalHom N).comp (toK K)
  have hρ : ∀ (g : GaloisAlgebraFixingSubgroup K) (x : N), algebraMap N Qb (ρ g x) = g.1 (algebraMap N Qb x) :=
    fun g x => AlgEquiv.restrictNormal_commutes (toK K g) N x
  have hρ' : ∀ (g : GaloisAlgebraFixingSubgroup K) (x : 𝓞 N), algebraMap _ AlgebraicIntegers₂ (ρ g • x) = g.1 • algebraMap _ AlgebraicIntegers₂ x :=
    fun g x => NumberField.RingOfIntegers.ext (hρ g x)
  have hs : Function.Surjective ρ := fun s => by
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := N) Qb s
    exact ⟨⟨g.restrictScalars ℚ, g.commutes⟩, rfl⟩
  have hk : ρ.ker = (GaloisAlgebraFixingSubgroup N).subgroupOf (GaloisAlgebraFixingSubgroup K) := by
    ext g
    refine ⟨fun h x => ?_, fun h => AlgEquiv.ext fun x => (algebraMap N Qb).injective ?_⟩
    · exact (hρ g x).symm.trans (by rw [show ρ g = 1 from h]; rfl)
    · rw [hρ]; exact h x
  have hc : ∀ J : Subgroup G, Nat.card ((J.subgroupOf (GaloisAlgebraFixingSubgroup K)).map ρ) =
      (GaloisAlgebraFixingSubgroup N).relIndex (J ⊓ GaloisAlgebraFixingSubgroup K) := fun J => by
    rw [← Subgroup.relIndex_ker, hk, ← Subgroup.inf_subgroupOf_right J,
      Subgroup.relIndex_subgroupOf inf_le_right]
  have hmul : ∀ (g : GaloisAlgebraFixingSubgroup K) (h : G) (hh : h ∈ Gal N₀),
      ρ ⟨g * h, mul_mem g.2 (galoisAlgebraFixingSubgroup_le K N (hN ▸ hh))⟩ = ρ g := fun g h hh => by
    have : (⟨h, galoisAlgebraFixingSubgroup_le K N (hN ▸ hh)⟩ : GaloisAlgebraFixingSubgroup K) ∈ ρ.ker := by rw [hk]; exact (hN ▸ hh : h ∈ GaloisAlgebraFixingSubgroup N)
    exact (map_mul ρ g ⟨h, _⟩).trans (by rw [show ρ _ = 1 from this, mul_one])
  set Q := P.under (𝓞 N)
  have hI : ((Ine P).subgroupOf (GaloisAlgebraFixingSubgroup K)).map ρ = Q.inertia (N ≃ₐ[K] N) := by
    ext s
    constructor
    · rintro ⟨g, hg, rfl⟩ x
      change algebraMap _ AlgebraicIntegers₂ _ ∈ P
      rw [map_sub, hρ']; exact hg _
    · intro h
      obtain ⟨g, rfl⟩ := hs s
      obtain ⟨n, hn, hi⟩ := exists_mul_mem_inertia₂ N₀ P g (fun a => by
        obtain ⟨b, e⟩ := h1 a
        rw [e, ← hρ', ← map_sub]; exact h b)
      exact ⟨_, hi, hmul g n hn⟩
  have hmem : ∀ (g : GaloisAlgebraFixingSubgroup K) (x : 𝓞 N), x ∈ ρ g • Q ↔ algebraMap _ AlgebraicIntegers₂ x ∈ g.1 • P := fun g x => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      ← map_inv]
    change algebraMap _ AlgebraicIntegers₂ _ ∈ P ↔ _
    rw [hρ']; rfl
  have hD : ((Dec P).subgroupOf (GaloisAlgebraFixingSubgroup K)).map ρ = MulAction.stabilizer (N ≃ₐ[K] N) Q := by
    ext s
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [MulAction.mem_stabilizer_iff]
      ext x; rw [hmem, show g.1 • P = P from hg]; rfl
    · intro h
      obtain ⟨g, rfl⟩ := hs s
      have e : P.under (𝓞 N₀) = (g.1⁻¹ • P).under (𝓞 N₀) := by
        ext a
        obtain ⟨b, e⟩ := h1 a
        have := hmem g⁻¹ b
        rw [map_inv, MulAction.mem_stabilizer_iff.1 (inv_mem h)] at this
        change algebraMap _ AlgebraicIntegers₂ a ∈ P ↔ algebraMap _ AlgebraicIntegers₂ a ∈ g.1⁻¹ • P
        rw [e]; exact this
      obtain ⟨n, hn, hi⟩ := trans_primes N₀ P _ e
      have hd : g.1 * n ∈ Dec P := by rw [mem_Dec, mul_smul, ← hi, smul_inv_smul]
      exact ⟨⟨g * n, mul_mem g.2 (galoisAlgebraFixingSubgroup_le K N (hN ▸ hn))⟩, hd, hmul g n hn⟩
  have : Q.IsMaximal := Ideal.IsMaximal.under _ P
  let p := Q.under (𝓞 K)
  have : p.IsMaximal := Ideal.IsMaximal.under _ Q
  have : Finite (𝓞 K ⧸ p) := Ideal.finiteQuotientOfFreeOfNeBot _
    (Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (NumberField.RingOfIntegers.not_isField K))
  have e1 := Ideal.card_inertia_eq_ramificationIdxIn (G := N ≃ₐ[K] N) p Q
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p Q (N ≃ₐ[K] N)] at e1
  have e2 := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := N ≃ₐ[K] N) p Q
  rw [← hc, ← hc, hI, hD, e2, e1]
  exact ⟨rfl, rfl⟩
theorem dict (P : Ideal AlgebraicIntegers₂) [P.IsMaximal] :
    ((P.under (𝓞 N)).ramificationIdx (𝓞 K) = 1 ↔ Ine P ⊓ GaloisAlgebraFixingSubgroup K ≤ GaloisAlgebraFixingSubgroup N) ∧
    ((P.under (𝓞 N)).ramificationIdx (𝓞 K) = 1 ∧ (P.under (𝓞 N)).inertiaDeg (𝓞 K) = 1 ↔
      Dec P ⊓ GaloisAlgebraFixingSubgroup K ≤ GaloisAlgebraFixingSubgroup N) := by
  have : IsGalois K Qb := IsGalois.tower_top_of_isGalois ℚ K Qb
  let M := IntermediateField.normalClosure K N Qb
  have : FiniteDimensional ℚ M := Module.Finite.trans K M
  have : NumberField M := NumberField.mk
  have : IsGalois K M :=
    { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
      to_normal := normalClosure.normal K N Qb }
  have : IsGalois N M := IsGalois.tower_top_of_isGalois K N M
  obtain ⟨a1, a2⟩ := cards K M P
  obtain ⟨b1, b2⟩ := cards N M P
  have : (P.under (𝓞 M)).LiesOver (P.under (𝓞 N)) := ⟨by simp only [Ideal.under_under]⟩
  have : (P.under (𝓞 M)).IsMaximal := Ideal.IsMaximal.under _ P
  have t1 := Ideal.ramificationIdx_tower (R := 𝓞 K) (P.under (𝓞 N)) (P.under (𝓞 M))
  have t2 := Ideal.inertiaDeg_tower (R := 𝓞 K) (P.under (𝓞 N)) (P.under (𝓞 M))
  have p1 := Ideal.ramificationIdx_pos (R := 𝓞 N) (P.under (𝓞 M))
  have p2 := Ideal.inertiaDeg_pos (R := 𝓞 N) (P.under (𝓞 M))
  have key : ∀ J : Subgroup G, (GaloisAlgebraFixingSubgroup M).relIndex (J ⊓ GaloisAlgebraFixingSubgroup N) * (GaloisAlgebraFixingSubgroup N).relIndex (J ⊓ GaloisAlgebraFixingSubgroup K) =
      (GaloisAlgebraFixingSubgroup M).relIndex (J ⊓ GaloisAlgebraFixingSubgroup K) := fun J => by
    have := Subgroup.relIndex_inf_mul_relIndex (GaloisAlgebraFixingSubgroup M) (GaloisAlgebraFixingSubgroup N) (J ⊓ GaloisAlgebraFixingSubgroup K)
    rwa [inf_eq_left.2 (galoisAlgebraFixingSubgroup_le N M), inf_left_comm, inf_eq_left.2 (galoisAlgebraFixingSubgroup_le K N)] at this
  have k1 := key (Ine P)
  have k2 := key (Dec P)
  rw [← a1, ← b1, t1, mul_comm] at k1
  rw [← a2, ← b2, t1, t2, mul_mul_mul_comm, mul_comm] at k2
  rw [← Subgroup.relIndex_eq_one, ← Subgroup.relIndex_eq_one,
    Nat.eq_of_mul_eq_mul_right p1 k1, Nat.eq_of_mul_eq_mul_right (Nat.mul_pos p1 p2) k2, mul_eq_one]
  exact ⟨Iff.rfl, Iff.rfl⟩
end
lemma algebraFixingSubgroup_eq_galois (k : Fld) : GaloisAlgebraFixingSubgroup k = Gal k := by
  ext g; rw [mem_Gal]; exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x x.2⟩
theorem unramAt_iff (k : Fld) [NumberField k] (P : Ideal AlgebraicIntegers₂) [P.IsMaximal] :
    UnramAt P k ↔ (P.under (𝓞 k)).ramificationIdx (𝓞 ℚ) = 1 := by
  have : GaloisAlgebraFixingSubgroup ℚ = ⊤ := eq_top_iff.2 fun g _ x => g.commutes x
  rw [(dict ℚ k P).1, this, inf_top_eq, algebraFixingSubgroup_eq_galois]; rfl
end TB9
end
section
open scoped NumberField Pointwise Matrix
open IsDedekindDomain TB9
namespace TC9
variable {m l : ℕ} {k N K : Fld} {P : Ideal AlgebraicIntegers₂}
lemma fld_of_sub (H : Subgroup G) (hN : FiniteDimensional ℚ N) (h : Gal N ≤ H) :
    ∃ N' : Fld, FiniteDimensional ℚ N' ∧ Gal N' = H := by
  have ho : IsOpen (H : Set G) := Subgroup.isOpen_mono h (isOpen_Gal N)
  have e : Gal (IntermediateField.fixedField H) = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen ho⟩
  have hle : IntermediateField.fixedField H ≤ N := fun x hx =>
    mem_of_fixed fun g hg => mem_Gal.1 (e.ge (h hg)) x hx
  exact ⟨_, Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective, e⟩
end TC9
end
section
open scoped NumberField
open IsDedekindDomain TB9 NumberField IntermediateField
namespace TC9
theorem tameExists : TameExists := by
  intro P q t hP hq ht hqt hqP
  have : NeZero t := ⟨ht.ne_zero⟩
  have htP : (t : AlgebraicIntegers₂) ∉ P := fun h => hqt (prime_unique hP.ne_top hq ht hqP h)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (q : Qb) ht.pos
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb t
  have hq0 : (q : Qb) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hα0 : α ≠ 0 := by rintro rfl; exact hq0 (by rw [← hα, zero_pow ht.ne_zero])
  have hr : ∀ g : G, (g α / α) ^ t = 1 := fun g => by
    rw [div_pow, ← map_pow, hα, map_natCast, div_self hq0]
  have hfix : ∀ z : Qb, z ^ t = 1 → ∀ g ∈ Ine P, g z = z := fun z hz g hg => by
    let y : AlgebraicIntegers₂ := ⟨z, IsIntegral.of_pow ht.pos (hz ▸ isIntegral_one)⟩
    exact congrArg (fun y : AlgebraicIntegers₂ => (y : Qb))
      (inertia_smul_rootOfUnity (z := y) htP (RingOfIntegers.ext hz) hg)
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  have h0 : ∀ g : G, φ (g α / α) ≠ 0 := fun g => by simp [hα0]
  refine ⟨fun g => Units.mk0 _ (h0 g), fun a ha b _ => Units.ext ?_, fun g => Units.ext ?_, ?_,
    ℚ⟮α⟯, fd_adjoin α, fun g hg => Units.ext ?_⟩
  · change φ _ = φ _ * φ _
    rw [← map_mul, ← hfix _ (hr b) a ha, map_div₀ a, AlgEquiv.mul_apply]
    have : a α ≠ 0 := by simpa using hα0
    congr 1; field_simp
  · change φ _ ^ t = 1
    rw [← map_pow, hr, map_one]
  · by_contra! h
    have hI : ∀ g ∈ Ine P, g α = α := fun g hg => by
      have := φ.injective ((congrArg Units.val (h g hg)).trans (map_one φ).symm)
      exact (div_eq_one_iff_eq hα0).1 this
    have := fd_adjoin α; have := fd_adjoin ζ
    have : FiniteDimensional ℚ ↥(ℚ⟮α⟯ ⊔ ℚ⟮ζ⟯) := finiteDimensional_sup _ _
    have := nf ⊥
    have hG : GalOver ⊥ (ℚ⟮α⟯ ⊔ ℚ⟮ζ⟯) := ⟨bot_le, fun g _ s hs => by
      rw [Gal_sup, Subgroup.mem_inf, mem_Gal_adjoin, mem_Gal_adjoin] at hs ⊢
      obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (hr g⁻¹)
      obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one (ξ := g⁻¹ ζ) (by
        rw [← map_pow, hζ.pow_eq_one, map_one])
      rw [eq_div_iff hα0] at hi
      have e1 : s (g⁻¹ α) = g⁻¹ α := by rw [← hi, map_mul, map_pow, hs.1, hs.2]
      have e2 : s (g⁻¹ ζ) = g⁻¹ ζ := by rw [← hj, map_pow, hs.2]
      simp only [AlgEquiv.mul_apply, e1, e2]
      simp⟩
    let u : (⊥ : Fld)ˣ := Units.mk0 q (by exact_mod_cast hq.ne_zero)
    have h1 := dvd_ord hG (P := P) (r := t) (fun g hg => by
      rw [Gal_sup, Subgroup.mem_inf, mem_Gal_adjoin, mem_Gal_adjoin]
      exact ⟨hI g hg.1, hfix ζ hζ.pow_eq_one g hg.1⟩) u
      ((le_sup_left : ℚ⟮α⟯ ≤ _) (mem_adjoin_simple_self ℚ α)) (by simpa [u] using hα)
    let e : 𝓞 (⊥ : Fld) ≃+* ℤ :=
      (RingOfIntegers.mapRingEquiv (botEquiv ℚ Qb).toRingEquiv).trans Rat.ringOfIntegersEquiv
    have hp : Prime (q : 𝓞 (⊥ : Fld)) := by
      rw [← MulEquiv.prime_iff e.toMulEquiv]
      change Prime (e q)
      rw [map_natCast]; exact Nat.prime_iff_prime_int.1 hq
    have h2 : (placeUnderMaximalIdeal₂ ⊥ P).asIdeal = Ideal.span {(q : 𝓞 (⊥ : Fld))} :=
      (((Ideal.span_singleton_prime hp.ne_zero).2 hp).isMaximal (by simpa using hp.ne_zero)).eq_of_le
        (placeUnderMaximalIdeal₂ ⊥ P).isPrime.ne_top (by
          rw [Ideal.span_singleton_le_iff_mem]; exact (nat_mem_under ⊥ P q).2 hqP) |>.symm
    have h3 : (placeUnderMaximalIdeal₂ ⊥ P).valuation (⊥ : Fld) (u : (⊥ : Fld)) = WithZero.exp (-1 : ℤ) := by
      rw [← HeightOneSpectrum.intValuation_singleton _ hp.ne_zero h2,
        ← HeightOneSpectrum.valuation_of_algebraMap (K := (⊥ : Fld))]
      rfl
    rw [ord, h3, WithZero.log_exp, neg_neg] at h1
    exact ht.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)
  · change φ _ = 1
    rw [mem_Gal_adjoin.1 hg.2, div_self hα0, map_one]
end TC9
end
section
open NumberField IsDedekindDomain Matrix
namespace TC9
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
theorem exp_lt : WithZero.exp (-1 : ℤ) < 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
theorem exists_unif : ∃ p : w.adicCompletion E, Valued.v p = WithZero.exp (-1 : ℤ) :=
  w.valuedAdicCompletion_surjective E _
theorem approx_int (x : w.adicCompletion E) (hx : Valued.v x ≤ 1) :
    ∃ a : 𝓞 E, Valued.v (algebraMap E (w.adicCompletion E) a - x) < 1 := by
  obtain ⟨p, hp⟩ := exists_unif w
  have hn := Valued.locally_const (x := p) (by rw [hp]; exact WithZero.exp_ne_zero)
  have hc : Continuous fun y : w.adicCompletion E => y - x + p := by fun_prop
  obtain ⟨c, hc⟩ := (HeightOneSpectrum.denseRange_algebraMap E w).mem_nhds
    ((hc.tendsto' x p (by simp)) hn)
  have hc' : Valued.v (algebraMap E (w.adicCompletion E) c - x + p) = Valued.v p := hc
  have h1 : Valued.v (algebraMap E (w.adicCompletion E) c - x) < 1 := by
    rw [← add_sub_cancel_right (algebraMap E (w.adicCompletion E) c - x) p]
    exact Valuation.map_sub_lt _ (hc' ▸ hp ▸ exp_lt) (hp ▸ exp_lt)
  have hv : ∀ e : E, Valued.v (algebraMap E (w.adicCompletion E) e) = w.valuation E e :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w
  have h2 : w.valuation E c ≤ 1 := by
    rw [← hv, ← sub_add_cancel (algebraMap E (w.adicCompletion E) c) x]
    exact Valuation.map_add_le _ h1.le hx
  obtain ⟨a, ha⟩ := w.exists_valuation_sub_lt_of_integer h2 1
  refine ⟨a, ?_⟩
  rw [← sub_add_sub_cancel _ (algebraMap E (w.adicCompletion E) c)]
  refine Valuation.map_add_lt _ ?_ h1
  rw [← map_sub, hv]; exact ha
theorem nonunit_iff (r : w.adicCompletionIntegers E) :
    IsLocalRing.residue _ r = 0 ↔ Valued.v (r : w.adicCompletion E) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  exact ⟨fun h => lt_of_le_of_ne r.2 h, fun h => h.ne⟩
theorem card_res : Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) =
    Ideal.absNorm w.asIdeal := by
  let f : 𝓞 E →+* IsLocalRing.ResidueField (w.adicCompletionIntegers E) :=
    (IsLocalRing.residue _).comp (algebraMap _ _)
  have hs : Function.Surjective f := fun y => by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨a, ha⟩ := approx_int w x x.2
    refine ⟨a, sub_eq_zero.1 ?_⟩
    rw [RingHom.comp_apply, ← map_sub, nonunit_iff]
    exact ha
  have hk : RingHom.ker f = w.asIdeal := by
    ext a
    rw [RingHom.mem_ker, RingHom.comp_apply, nonunit_iff,
      ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := E),
      ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation]
    rfl
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← hk]
  exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv).symm
end TC9
end
section
open NumberField IsDedekindDomain WithZero
namespace TC9
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
noncomputable def vl (w : HeightOneSpectrum (𝓞 E)) :
    (FiniteAdeleRing (𝓞 E) E)ˣ →* WithZero (Multiplicative ℤ) where
  toFun y := Valued.v ((y : FiniteAdeleRing (𝓞 E) E) w)
  map_one' := map_one (Valued.v : Valuation (w.adicCompletion E) _)
  map_mul' x y := map_mul (Valued.v : Valuation (w.adicCompletion E) _) (x.val w) (y.val w)
theorem ideleValuation_ne_zero (w : HeightOneSpectrum (𝓞 E)) (y) : vl w y ≠ 0 :=
  (IsUnit.map (vl w) (Group.isUnit y)).ne_zero
theorem ideleValuation_unitEmbedding (w : HeightOneSpectrum (𝓞 E)) (a : Eˣ) :
    vl w (FiniteAdeleRing.unitEmbedding (𝓞 E) E a) = w.valuation E a :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
theorem exists_unit (f : ∀ w : HeightOneSpectrum (𝓞 E), w.adicCompletion E) (h0 : ∀ w, f w ≠ 0)
    (h1 : ∀ᶠ w in Filter.cofinite, Valued.v (f w) = 1) :
    ∃ y : (FiniteAdeleRing (𝓞 E) E)ˣ, ∀ w, (y : FiniteAdeleRing (𝓞 E) E) w = f w := by
  let a : FiniteAdeleRing (𝓞 E) E := ⟨f, h1.mono fun w hw => hw.le⟩
  have : IsUnit a := FiniteAdeleRing.isUnit_iff.2 ⟨h0, h1⟩
  exact ⟨this.unit, fun _ => rfl⟩
variable [IsCMField E]
theorem cPl_cPl (w : Pl E) : cPl E (cPl E w) = w := by
  ext a
  have : IsCMField.ringOfIntegersComplexConj E (IsCMField.ringOfIntegersComplexConj E a) = a :=
    RingOfIntegers.ext (by simp)
  simp [cPl, HeightOneSpectrum.comap, this]
end TC9
end
section
open NumberField IsDedekindDomain WithZero
open scoped WithZeroTopology
namespace TC9
variable {E : Type} [Field E] [NumberField E]
theorem exists_phi (c : E →+* E) (v w : HeightOneSpectrum (𝓞 E))
    (h : ∀ e, w.valuation E (c e) = v.valuation E e) :
    ∃ φ : v.adicCompletion E →+* w.adicCompletion E, Continuous φ ∧
      (∀ e : E, φ (algebraMap E _ e) = algebraMap E _ (c e)) ∧ ∀ x, Valued.v (φ x) = Valued.v x := by
  let f : WithVal (v.valuation E) →+* w.adicCompletion E :=
    ((algebraMap E _).comp c).comp (WithVal.equiv _).toRingHom
  have hv : ∀ (u : HeightOneSpectrum (𝓞 E)) (e : E),
      Valued.v (algebraMap E (u.adicCompletion E) e) = u.valuation E e := fun u =>
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' u
  have hf : Continuous f := by
    refine continuous_of_continuousAt_zero f fun s hs => ?_
    rw [map_zero] at hs
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hs
    have hc : Continuous (Valued.v : WithVal (v.valuation E) → _) :=
      Valued.continuous_valuation_of_surjective (.of_comp (g := (WithVal.equiv _).symm)
        (v.valuation_surjective E))
    have := (hc.tendsto' 0 0 (map_zero _))
      (WithZeroTopology.Iio_mem_nhds_zero (γ := MonoidWithZeroHom.ValueGroup₀.embedding γ.val) (by simp))
    refine Filter.mem_map.2 (Filter.mem_of_superset (Filter.mem_map.1 this) fun x hx => hγ ?_)
    rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
    exact ((hv w _).trans (h _)).trans_lt hx
  let φ := (UniformSpace.Completion.extensionHom f hf).comp
    (HeightOneSpectrum.adicCompletion.equiv E v).toRingHom
  have h1 : Continuous φ := UniformSpace.Completion.continuous_extension.comp
    (HeightOneSpectrum.adicCompletion.continuous_toCompletion E v)
  have h2 : ∀ e : E, φ (algebraMap E _ e) = algebraMap E _ (c e) := fun e =>
    UniformSpace.Completion.extensionHom_coe f hf ((WithVal.equiv _).symm e)
  refine ⟨φ, h1, h2, fun x => ?_⟩
  refine (HeightOneSpectrum.denseRange_algebraMap E v).induction_on x (isClosed_eq
    ((Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)).comp h1)
    (Valued.continuous_valuation_of_surjective (v.valuedAdicCompletion_surjective E))) fun e => ?_
  rw [h2, hv, hv, h]
variable [IsCMField E]
theorem val_cPl (w : Pl E) (e : E) :
    w.valuation E (IsCMField.complexConj E e) = (cPl E w).valuation E e := by
  have H : ∀ r : 𝓞 E, w.valuation E (IsCMField.complexConj E (algebraMap _ E r)) =
      (cPl E w).valuation E (algebraMap _ E r) := fun r => by
    let σ := (IsCMField.ringOfIntegersComplexConj E).toRingEquiv
    change w.valuation E (σ r) = (cPl E w).valuation E r
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]
    have key : ∀ n : ℕ, w.intValuation (σ r) ≤ exp (-(n : ℤ)) ↔
        (cPl E w).intValuation r ≤ exp (-(n : ℤ)) := fun n => by
      rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
        HeightOneSpectrum.intValuation_le_pow_iff_mem, ← Ideal.mem_comap, ← Ideal.map_symm,
        Ideal.map_pow, Ideal.map_symm]
      rfl
    by_cases hr : r = 0
    · simp [hr]
    have h1 := w.intValuation_if_neg (r := σ r) (by simpa using hr)
    have h2 := (cPl E w).intValuation_if_neg hr
    exact le_antisymm (h2.ge.trans' ((key _).2 h2.le)) (h1.ge.trans' ((key _).1 h1.le))
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) e
  simp only [map_div₀, H]
theorem adConjExists : AdConjExists := by
  intro E _ _ _
  choose φ h1 h2 h3 using exists_phi (E := E) (IsCMField.complexConj E).toRingEquiv.toRingHom
  have hi : Function.Injective (cPl E) := Function.LeftInverse.injective cPl_cPl
  let c : FiniteAdelesOf E →+* FiniteAdelesOf E :=
    { toFun := fun x => ⟨fun w => φ (cPl E w) w (val_cPl w) (x (cPl E w)),
        (hi.tendsto_cofinite.eventually x.2).mono fun w hw => (h3 _ _ _ _).le.trans hw⟩
      map_one' := FiniteAdeleRing.ext _ fun w => map_one (φ (cPl E w) w (val_cPl w))
      map_zero' := FiniteAdeleRing.ext _ fun w => map_zero (φ (cPl E w) w (val_cPl w))
      map_mul' := fun x y => FiniteAdeleRing.ext _ fun w => map_mul (φ (cPl E w) w (val_cPl w)) _ _
      map_add' := fun x y => FiniteAdeleRing.ext _ fun w => map_add (φ (cPl E w) w (val_cPl w)) _ _ }
  have hcc : ∀ x, c (c x) = x := fun x => FiniteAdeleRing.ext _ fun w => by
    have : ∀ u v h h', u = w → φ v w h (φ u v h' (x u)) = x w := by
      rintro u v h h' rfl
      refine (HeightOneSpectrum.denseRange_algebraMap E u).induction_on (x u)
        (isClosed_eq ((h1 _ _ _).comp (h1 _ _ _)) continuous_id) fun e => ?_
      rw [h2, h2]
      exact congrArg _ (IsCMField.complexConj_apply_apply E e)
    exact this _ _ _ _ (cPl_cPl w)
  refine ⟨⟨RingEquiv.ofRingHom c c (RingHom.ext hcc) (RingHom.ext hcc), hcc,
    fun a => FiniteAdeleRing.ext _ fun w => h2 _ _ _ a, fun x w => ?_⟩⟩
  refine (h3 _ _ (val_cPl _) (x (cPl E (cPl E w)))).trans ?_
  rw [cPl_cPl]
end TC9
end
section
open NumberField IsDedekindDomain Filter
namespace TotallyRealFieldSetting
namespace GlobalRamificationIndex
variable {F K : TotallyRealField₂}
theorem eIdx_eq (h : F ≤ K) (w : FinitePlaceOf K) : letI := (incl h).toAlgebra
    eIdx h w = (belowF h w).asIdeal.ramificationIdx' w.asIdeal := rfl
end GlobalRamificationIndex
end TotallyRealFieldSetting
end
section
open scoped NumberField Pointwise Matrix Classical
open TB9 TC9 IsDedekindDomain NumberField MeasureTheory
noncomputable section
namespace WeilGroupLocal
namespace T
structure Weil : Prop where
  mem : ∀ (x : Pt) g, g ∈ x.W ↔ ∃ n, IsDeg x.k x.P g n
  uniq : ∀ (x : Pt) g n, IsDeg x.k x.P g n → deg x.k x.P g = n
  le : ∀ x : Pt, InertiaSubgroupOver x.k x.P ≤ x.W ∧ x.W ≤ x.D
  mul : ∀ x : Pt, ∀ a ∈ x.W, ∀ b ∈ x.W, deg x.k x.P (a * b) = deg x.k x.P a + deg x.k x.P b
  ker : ∀ x : Pt, ∀ a ∈ x.W, (deg x.k x.P a = 0 ↔ a ∈ InertiaSubgroupOver x.k x.P) ∧ (deg x.k x.P a = 1 ↔ IsFrob x.k x.P a)
  phi : ∀ x : Pt, Phi x.k x.P ∈ x.W ∧ deg x.k x.P (Phi x.k x.P) = -1 ∧ 1 < x.q ∧ x.q = Ideal.absNorm x.v.asIdeal
  dense : ∀ (x : Pt) (N : Fld), FiniteDimensional ℚ N → ∀ d ∈ x.D, ∃ w ∈ x.W, w⁻¹ * d ∈ Gal N
  conj : ∀ (x : Pt) (s g : G), s ∈ Gal x.k → (g ∈ WW x.k (s • x.P) ↔ s⁻¹ * g * s ∈ x.W) ∧
    deg x.k (s • x.P) g = deg x.k x.P (s⁻¹ * g * s)
  sub : ∀ x y : Pt, x.FieldWithPlaceLe y → y.W = x.W ⊓ Gal y.k ∧ ∃ f : ℕ, 0 < f ∧ y.q = x.q ^ f ∧
    (∀ g ∈ y.W, deg x.k x.P g = f * deg y.k y.P g) ∧ (y.W.subgroupOf x.W).FiniteIndex ∧
    y.W.relIndex x.W = (InertiaSubgroupOver y.k y.P).relIndex (InertiaSubgroupOver x.k x.P) * f
  idx : ∀ {F K : TotallyRealFieldSetting.TotallyRealField₂} (h : F ≤ K) (w : TotallyRealFieldSetting.FinitePlaceOf K),
    (InertiaSubgroupOver K.K (pt K w).P).relIndex (InertiaSubgroupOver F.K (pt K w).P) = TotallyRealFieldSetting.eIdx h w ∧
    (WW K.K (pt K w).P).relIndex (WW F.K (pt K w).P) = TotallyRealFieldSetting.deg h (.inl w)
  mv : ∀ x y : Pt, x.k ≤ y.k → y.P.under (𝓞 x.k) = x.v.asIdeal → mv x y ∈ Gal x.k ∧ y.P = mv x y • x.P
structure Rec : Prop where
  ext : ∀ x y : Pt, x.FieldWithPlaceLe y → ∃! f, x.IsExt y f
  spec : ∀ (x : Pt) (w : x.W) (g : x.D), (g : G) = w → localArtinMap x (localWeilReciprocity x w) = (toAb g)⁻¹
  surj : ∀ x : Pt, Function.Surjective (localWeilReciprocity x)
  val : ∀ (x : Pt) (w : x.W), Valued.v (localWeilReciprocity x w : x.K) = WithZero.exp (deg x.k x.P w)
  norm : ∀ x y : Pt, x.FieldWithPlaceLe y → ∀ (w : x.W) (w' : y.W), (w : G) = w' →
    (localWeilReciprocity x w : x.K) = x.nm y (localWeilReciprocity y w')
  conj : ∀ (x : Pt) P' hP' ho' (w : x.W) (w' : WW x.k P'), ∀ s ∈ Gal x.k, P' = s • x.P →
    (w' : G) = s * w * s⁻¹ → localWeilReciprocity ⟨x.k, x.fd, x.v, P', hP', ho'⟩ w' = localWeilReciprocity x w
  ch1 : ∀ (x : Pt) θ, IsCh x.k x.P 1 θ ↔ ∃ χ : x.Kˣ →* ℂˣ, Continuous χ ∧ θ = chQ x χ
structure Psi : Prop where
  std : ∀ x : Pt, (∃! ψ, IsStd x ψ) ∧ GoodPsi x (psi x)
  tr : ∀ x y : Pt, x.FieldWithPlaceLe y → ∀ b, psi y b = psi x (x.tr y b)
  sd : ∀ (x : Pt) ψ, GoodPsi x ψ → (sd x ψ).IsAddHaarMeasure ∧
    (sd x ψ).real x.O = (x.q : ℝ) ^ (-(nPsi x ψ : ℝ) / 2)
  conductorPsi : ∀ (x : Pt) ψ, GoodPsi x ψ → ∀ n : ℤ,
    (∀ y : x.K, Valued.v y ≤ WithZero.exp n → ψ y = 1) ↔ n ≤ nPsi x ψ
  ae : ∀ (k : Fld) [NumberField k], ∀ᶠ v in Filter.cofinite, nPsi (ptV k v) (psi (ptV k v)) = 0
structure Hecke : Prop where
  spec : ∀ (k : Fld) [NumberField k] (A : Type) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] (χ : Gal k →* A), Continuous χ → Continuous (hecke k χ) ∧
    (∀ u, hecke k χ (principalIdele₃ k u) = 1) ∧ (∀ a g, globalArtinMap k a = toAb g → hecke k χ a = (χ g)⁻¹) ∧
    (∀ v P hP ho (w : WW k P) (g : Gal k) a, (g : G) = w →
      IsLocalIdeleAt v (localWeilReciprocity ⟨k, inferInstance, v, P, hP, ho⟩ w) a → hecke k χ a = χ g)
  surj : ∀ (k : Fld) [NumberField k] (A : Type) [CommGroup A] (μ : IdeleGroup₂ k →* A),
    IsOpen (μ.ker : Set (IdeleGroup₂ k)) → μ.ker.FiniteIndex → (∀ u, μ (principalIdele₃ k u) = 1) →
    ∃ (χ : Gal k →* A) (N : Fld), FiniteDimensional ℚ N ∧ (∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) ∧
      hecke k χ = μ
end T
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise Classical
open TB9 TC9 IsDedekindDomain NumberField Filter Topology NumberField.Set
noncomputable section
namespace WeilGroupLocal
section den
variable {K : Type} [Field K] [NumberField K]
def wtN (s : ℝ) (v : HeightOneSpectrum (𝓞 K)) : ℝ := (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)
lemma primeNormWeight_nonneg (s : ℝ) (v : HeightOneSpectrum (𝓞 K)) : 0 ≤ wtN s v := by unfold wtN; positivity
lemma primeIdealZetaSum_eq_tsum_indicator (A : Set (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    primeIdealZetaSum A s = ∑' v, A.indicator (wtN s) v := tsum_subtype A (wtN s)
lemma primeIdealZetaSum_univ (s : ℝ) : primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s =
    ∑' v : HeightOneSpectrum (𝓞 K), wtN s v := by
  rw [primeIdealZetaSum_eq_tsum_indicator]; simp
lemma ev_sum {A : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} (h : HasDirichletDensity A δ) (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝[>] (1 : ℝ), Summable (wtN (K := K) s) ∧ 0 < ∑' v : HeightOneSpectrum (𝓞 K), wtN s v := by
  filter_upwards [h.eventually (lt_mem_nhds hδ)] with s hs
  rw [primeIdealZetaSum_univ] at hs
  have h0 : ∑' v : HeightOneSpectrum (𝓞 K), wtN s v ≠ 0 := fun e => by simp [e] at hs
  exact ⟨by_contra fun n => h0 (tsum_eq_zero_of_not_summable n),
    lt_of_le_of_ne (tsum_nonneg (primeNormWeight_nonneg s)) h0.symm⟩
lemma den_compl {A : Set (HeightOneSpectrum (𝓞 K))} (h : HasDirichletDensity A 1) :
    HasDirichletDensity Aᶜ 0 := by
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_self] at this
  refine this.congr' ?_
  filter_upwards [ev_sum h one_pos] with s hs
  rw [primeIdealZetaSum_univ, primeIdealZetaSum_eq_tsum_indicator, primeIdealZetaSum_eq_tsum_indicator, eq_div_iff hs.2.ne', sub_mul, div_mul_cancel₀ _ hs.2.ne', one_mul,
    ← hs.1.tsum_sub (hs.1.indicator _)]
  congr 1; funext v; by_cases hv : v ∈ A <;> simp [hv]
lemma not_sub {A B : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} (h : HasDirichletDensity A δ)
    (hδ : 0 < δ) (hB : HasDirichletDensity B 0) : ¬ A ⊆ B := fun hs => by
  refine hδ.not_ge (le_of_tendsto_of_tendsto h hB ?_)
  filter_upwards [ev_sum h hδ] with s hs'
  refine div_le_div_of_nonneg_right ?_ (primeIdealZetaSum_nonneg _ _)
  rw [primeIdealZetaSum_eq_tsum_indicator, primeIdealZetaSum_eq_tsum_indicator]
  exact (hs'.1.indicator _).tsum_le_tsum (fun v => Set.indicator_le_indicator_of_subset hs
    (primeNormWeight_nonneg s) v) (hs'.1.indicator _)
lemma den_fin {U F : Set (HeightOneSpectrum (𝓞 K))} (h : HasDirichletDensity U 1) {v₀} (hv : v₀ ∉ U)
    (hF : F.Finite) : HasDirichletDensity F 0 := by
  have h1 := (den_compl h).const_mul ((F.ncard : ℝ) * (Ideal.absNorm v₀.asIdeal : ℝ) ^ (2 : ℝ))
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun s => div_nonneg (primeIdealZetaSum_nonneg _ _)
    (primeIdealZetaSum_nonneg _ _)) ?_ h1
  filter_upwards [ev_sum h one_pos, Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s hs h2
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((primeIdealZetaSum_le_card_of_finite hF
    (by linarith [h2.1])).trans ?_) (primeIdealZetaSum_nonneg _ _)
  rw [mul_assoc]
  refine le_mul_of_one_le_right (Nat.cast_nonneg _) ?_
  have h3 : wtN s v₀ ≤ primeIdealZetaSum Uᶜ s := by
    rw [primeIdealZetaSum_eq_tsum_indicator]
    have := (hs.1.indicator Uᶜ).le_tsum v₀ fun v _ => Set.indicator_nonneg (fun a _ => primeNormWeight_nonneg s a) v
    simpa [hv] using this
  have h4 : (1 : ℝ) ≤ Ideal.absNorm v₀.asIdeal := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by simp [Ideal.absNorm_eq_zero_iff, v₀.ne_bot])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [wtN, ← Real.rpow_add (by linarith)]
  exact Real.one_le_rpow h4 (by linarith [h2.2])
end den
lemma IsFrob.conj {k : Fld} {P : Ideal AlgebraicIntegers₂} {φ h : G} (hφ : IsFrob k P φ) (hh : h ∈ Gal k) :
    IsFrob k (h • P) (h * φ * h⁻¹) := by
  refine ⟨mul_mem (mul_mem hh hφ.1) (inv_mem hh), fun x => ?_⟩
  rw [← Same.under ⟨h, hh, rfl⟩, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  simpa [smul_sub, mul_smul, smul_pow'] using hφ.2 (h⁻¹ • x)
lemma smul_max {P : Ideal AlgebraicIntegers₂} (hP : P.IsMaximal) (g : G) : (g • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G AlgebraicIntegers₂ g)
lemma fin_quot {k L : Fld} [FiniteDimensional ℚ L] :
    Finite (Gal k ⧸ (Gal L).subgroupOf (Gal k)) :=
  Subgroup.quotient_finite_of_isOpen _ ((isOpen_Gal L).preimage continuous_subtype_val)
lemma cheb_fin (h : Cheb) (k : Fld) [NumberField k] {F : Set (HeightOneSpectrum (𝓞 k))}
    (hF : F.Finite) : HasDirichletDensity F 0 := by
  obtain ⟨n, hn⟩ := ram_bound (N := k) inferInstance
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (n + 3)
  obtain ⟨P, hP, hpP⟩ := Ideal.exists_le_maximal (Ideal.span {(p : AlgebraicIntegers₂)}) (by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    have : IsUnit (p : ℤ) := by
      have := (isUnit_map_iff (algebraMap ℤ AlgebraicIntegers₂) (p : ℤ)).1 (by simpa using hu)
      exact this
    exact (Nat.prime_iff_prime_int.1 hpp).not_isUnit this)
  have hpP' : (p : AlgebraicIntegers₂) ∈ P := hpP (Ideal.mem_span_singleton_self _)
  obtain ⟨θ, h1, -, ⟨g, hg, hne⟩, -⟩ := tameExists P p 2 hP hpp Nat.prime_two (by omega) hpP'
  have hg1 : g ≠ 1 := by
    rintro rfl
    have := h1 1 hg 1 hg
    simp at this; exact hne this
  obtain ⟨y, hy⟩ : ∃ y, g y ≠ y := by
    by_contra hc; push Not at hc; exact hg1 (AlgEquiv.ext hc)
  have := fd_adjoin y
  obtain ⟨L, hL, hle, hN⟩ := exists_normal (k ⊔ IntermediateField.adjoin ℚ {y})
  have := fin_quot (k := k) (L := L)
  have hd := h k L hL ⟨le_sup_left.trans hle, fun g _ => hN g⟩ Set.univ (by simp)
  rw [Set.ncard_univ, div_self (by exact_mod_cast Nat.card_pos.ne')] at hd
  refine den_fin hd (v₀ := placeUnderMaximalIdeal₂ k P) (fun hv => hy ?_) hF
  exact mem_Gal_adjoin.1 (Gal_anti (le_sup_right.trans hle)
    ((hv P hP rfl).1 ⟨hg, hn p hpp (by omega) P hP hpP' hg⟩))
lemma cheb_main (h : Cheb) (k N : Fld) [NumberField k] (hN : FiniteDimensional ℚ N) (hG : GalOver k N)
    {g : G} (hg : g ∈ Gal k) {Z : Set (HeightOneSpectrum (𝓞 k))} (hZ : HasDirichletDensity Z 0) :
    ∃ v ∉ Z, ∃ P : Ideal AlgebraicIntegers₂, P.IsMaximal ∧ P.under (𝓞 k) = v.asIdeal ∧
      Ine P ⊓ Gal k ≤ Gal N ∧ ∃ φ, IsFrob k P φ ∧ φ⁻¹ * g ∈ Gal N := by
  have := fin_quot (k := k) (L := N)
  let C : Set (Gal k ⧸ (Gal N).subgroupOf (Gal k)) :=
    {q | ∃ a : Gal k, q = ((a * ⟨g, hg⟩ * a⁻¹ : Gal k) : Gal k ⧸ _)}
  have hd := h k N hN hG C (by
    rintro x b ⟨a, e⟩
    refine ⟨b * a, ?_⟩
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at e ⊢
    have := hG.2 b b.2 _ e
    convert this using 1
    simp [mul_assoc])
  have hpos : 0 < C.ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨_, 1, rfl⟩
  obtain ⟨v, hv, hvZ⟩ := Set.not_subset.1 (not_sub hd
    (div_pos (by exact_mod_cast hpos) (by exact_mod_cast Nat.card_pos)) hZ)
  obtain ⟨P, hP, ho⟩ := exists_over k v
  obtain ⟨φ, hφ⟩ := exists_frob k P
  obtain ⟨a, e⟩ := (hv P hP ho).2 ⟨φ, hφ.1⟩ hφ
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at e
  have hP' : ((a : G)⁻¹ • P).IsMaximal := smul_max hP _
  have ho' : ((a : G)⁻¹ • P).under (𝓞 k) = v.asIdeal := by
    rw [← Same.under ⟨_, inv_mem a.2, rfl⟩, ho]
  refine ⟨v, hvZ, _, hP', ho', (hv _ hP' ho').1, _, IsFrob.conj hφ (inv_mem a.2), ?_⟩
  have := hG.2 _ (inv_mem a.2) _ e
  convert this using 1
  simp [mul_assoc]
theorem chebotarev (h : Cheb) : TB9.Chebotarev := by
  intro k N hN hG g hg B hB
  have : FiniteDimensional ℚ k := Module.Finite.of_injective
    (IntermediateField.inclusion hG.1).toLinearMap (IntermediateField.inclusion_injective hG.1)
  have := nf k
  obtain ⟨S, hS⟩ := exists_places k B hB
  obtain ⟨v, hv, P, hP, ho, h1, h2⟩ := cheb_main h k N hN hG hg (cheb_fin h k S.finite_toSet)
  refine ⟨P, hP, fun p hp hpP => hv ((hS v).2 ⟨p, hp, ?_⟩), h1, h2⟩
  rw [← ho]; exact (nat_mem_under k P p).2 hpP
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise Classical
open TB9 TC9 IsDedekindDomain NumberField Filter Topology WithZero
noncomputable section
namespace WeilGroupLocal
section
variable {k : Type} [Field k] [NumberField k]
def evI (v : HeightOneSpectrum (𝓞 k)) : IdeleGroup₂ k →* (v.adicCompletion k)ˣ :=
  (Units.map (RestrictedProduct.evalRingHom
    (fun w : HeightOneSpectrum (𝓞 k) => w.adicCompletion k) v).toMonoidHom).comp (MonoidHom.snd _ _)
lemma coe_ideleComponent₂ (v : HeightOneSpectrum (𝓞 k)) (a : IdeleGroup₂ k) : (evI v a : v.adicCompletion k) = a.2.val v := rfl
lemma continuous_ideleComponent₂ (v : HeightOneSpectrum (𝓞 k)) : Continuous (evI v) :=
  (Continuous.units_map _ (RestrictedProduct.continuous_eval v)).comp continuous_snd
lemma ideleComponent_principalIdele (v : HeightOneSpectrum (𝓞 k)) (u : kˣ) :
    evI v (principalIdele₃ k u) = Units.map (algebraMap k (v.adicCompletion k)).toMonoidHom u := Units.ext rfl
lemma IsLocalIdeleAt.self {v : HeightOneSpectrum (𝓞 k)} {b a} (h : IsLocalIdeleAt v b a) : evI v a = b := Units.ext h.2.1
lemma IsLocalIdeleAt.ne {v w : HeightOneSpectrum (𝓞 k)} {b a} (h : IsLocalIdeleAt v b a) (hw : w ≠ v) : evI w a = 1 :=
  Units.ext (h.2.2 w hw)
lemma exists_isLocalIdeleAt (v : HeightOneSpectrum (𝓞 k)) (b : (v.adicCompletion k)ˣ) : ∃ a, IsLocalIdeleAt v b a := by
  obtain ⟨y, hy⟩ := exists_unit (E := k) (Function.update (fun _ => 1) v b) (fun w => by
    by_cases h : w = v
    · subst h; simp
    · simp [h]) ((eventually_cofinite_ne v).mono fun w h => by simp [h])
  exact ⟨(1, y), rfl, by simp [hy], fun w h => by simp [hy, h]⟩
def UnitIdelesOutside (S : Set (HeightOneSpectrum (𝓞 k))) : Subgroup (IdeleGroup₂ k) :=
  ⨅ v, ⨅ _ : v ∉ S, ((vl v).comp (MonoidHom.snd _ _)).ker
lemma mem_unitIdelesOutside_iff {S : Set (HeightOneSpectrum (𝓞 k))} {a : IdeleGroup₂ k} :
    a ∈ UnitIdelesOutside S ↔ ∀ v ∉ S, Valued.v (evI v a : v.adicCompletion k) = 1 := by
  simp only [UnitIdelesOutside, Subgroup.mem_iInf]; rfl
lemma isOpen_unitIdelesOutside (S : Set (HeightOneSpectrum (𝓞 k))) : IsOpen (UnitIdelesOutside S : Set (IdeleGroup₂ k)) := by
  have h : IsOpen {x : FiniteAdeleRing (𝓞 k) k | ∀ v, v ∉ S → x.1 v ∈ v.adicCompletionIntegers k} :=
    RestrictedProduct.isOpen_forall_imp_mem
      (A := fun v : HeightOneSpectrum (𝓞 k) => (v.adicCompletionIntegers k : Set (v.adicCompletion k)))
      fun _ => Valued.isOpen_valuationSubring _
  convert (h.preimage (Units.continuous_val.comp continuous_snd)).inter
    (h.preimage (Units.continuous_coe_inv.comp continuous_snd)) using 1
  ext a
  simp only [SetLike.mem_coe, mem_unitIdelesOutside_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    ← forall_and, HeightOneSpectrum.mem_adicCompletionIntegers]
  refine forall₂_congr fun v _ => ?_
  change vl v a.2 = 1 ↔ vl v a.2 ≤ 1 ∧ vl v a.2⁻¹ ≤ 1
  rw [map_inv, inv_le_one₀ (zero_lt_iff.2 (ideleValuation_ne_zero v _)), le_antisymm_iff]
lemma pow_nhds (v : HeightOneSpectrum (𝓞 k)) {r : ℕ} (hr : r ≠ 0) :
    ∀ᶠ x : (v.adicCompletion k)ˣ in 𝓝 1, ∃ y, x = y ^ r := by
  let _ : NontriviallyNormedField (v.adicCompletion k) := Valued.toNontriviallyNormedField _ _
  have : CharZero (v.adicCompletion k) := algebraRat.charZero _
  have h := (hasStrictDerivAt_pow r (1 : v.adicCompletion k)).map_nhds_eq (by simpa using hr)
  have h1 : Set.range (fun x : v.adicCompletion k => x ^ r) ∈ 𝓝 1 := by
    rw [one_pow] at h; rw [← h]; exact range_mem_map
  filter_upwards [Units.continuous_val.continuousAt.preimage_mem_nhds (x := 1) h1] with x ⟨y, hy⟩
  have : y ≠ 0 := by rintro rfl; exact x.ne_zero (by simpa [hr] using hy.symm)
  exact ⟨Units.mk0 y this, Units.ext (by simpa using hy.symm)⟩
end
lemma exists_gal (hH : T.Hecke) {k : Fld} [NumberField k] {A : Type} [CommGroup A] [Finite A]
    (μ : IdeleGroup₂ k →* A) (ho : IsOpen (μ.ker : Set (IdeleGroup₂ k))) (hp : ∀ u, μ (principalIdele₃ k u) = 1) :
    ∃ (χ : Gal k →* A) (N : Fld), FiniteDimensional ℚ N ∧ (∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) ∧
      IsOpen (χ.ker : Set (Gal k)) ∧ (∀ a g, globalArtinMap k a = toAb g → μ a = (χ g)⁻¹) ∧
      ∀ v P hP ho (w : WW k P) (g : Gal k) a, (g : G) = w →
        IsLocalIdeleAt v (localWeilReciprocity ⟨k, inferInstance, v, P, hP, ho⟩ w) a → μ a = χ g := by
  obtain ⟨χ, N, hN, h1, rfl⟩ := hH.surj k A μ ho inferInstance hp
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have h2 : IsOpen (χ.ker : Set (Gal k)) := Subgroup.isOpen_mono (H₁ := (Gal N).subgroupOf (Gal k))
    h1 ((isOpen_Gal N).preimage continuous_subtype_val)
  have h3 : Continuous χ := continuous_of_continuousAt_one χ (by
    rw [ContinuousAt, map_one, nhds_discrete A, tendsto_pure]
    exact h2.mem_nhds (one_mem _))
  obtain ⟨-, -, h4, h5⟩ := hH.spec k A χ h3
  exact ⟨χ, N, hN, h1, h2, h4, h5⟩
lemma ideleComponent_infinite_eq_one {k : Type} [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k)) (x) :
    evI v (x, 1) = 1 := Units.ext rfl
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise
open TB9 TC9 ClassFieldAuxiliary
namespace WeilGroupLocal
variable {k k' : Fld} {P : Ideal AlgebraicIntegers₂} {φ g : G} {n : ℤ}
lemma inertiaSubgroupOver_le_decomposition : InertiaSubgroupOver k P ≤ TC9.loc k P := inf_le_inf_right _ (Ine_le_Dec P)
lemma mem_inertia_of_mem_inertiaSubgroupOver (h : g ∈ InertiaSubgroupOver k P) : g ∈ Ine P := h.1
lemma mem_gal_of_mem_inertiaSubgroupOver (h : g ∈ InertiaSubgroupOver k P) : g ∈ Gal k := h.2
lemma loc_Dec (h : g ∈ TC9.loc k P) : g ∈ Dec P := h.1
lemma loc_Gal (h : g ∈ TC9.loc k P) : g ∈ Gal k := h.2
lemma conj_Ine (hg : g ∈ Dec P) {s : G} (hs : s ∈ Ine P) : g⁻¹ * s * g ∈ Ine P :=
  mem_Ine_smul.1 (by rw [mem_Dec.1 hg]; exact hs)
lemma conj_mem_inertiaSubgroupOver (hg : g ∈ TC9.loc k P) {s : G} (hs : s ∈ InertiaSubgroupOver k P) : g⁻¹ * s * g ∈ InertiaSubgroupOver k P :=
  ⟨conj_Ine hg.1 hs.1, (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).inv_mem hg.2) hs.2) hg.2⟩
lemma conj_II' (hg : g ∈ TC9.loc k P) {s : G} (hs : s ∈ InertiaSubgroupOver k P) : g * s * g⁻¹ ∈ InertiaSubgroupOver k P := by
  simpa using conj_mem_inertiaSubgroupOver (inv_mem hg) hs
lemma exists_artinSchreier_pow_sub_self_eq_one {m : ℕ} (hm : 1 < m) : ∃ z : AlgebraicIntegers₂, z ^ m - z = 1 := by
  have hd : (Polynomial.X ^ m - (Polynomial.X + 1) : Polynomial ℤ).Monic :=
    Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow m) (by
      rw [Polynomial.degree_X_pow, ← Polynomial.C_1, Polynomial.degree_X_add_C]; exact_mod_cast hm)
  have hd' : (Polynomial.X ^ m - (Polynomial.X + 1) : Polynomial Qb).degree ≠ 0 := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (by
      rw [Polynomial.degree_X_pow, ← Polynomial.C_1, Polynomial.degree_X_add_C]; exact_mod_cast hm),
      Polynomial.degree_X_pow]
    exact_mod_cast (by omega : m ≠ 0)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hd'
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_add, Polynomial.eval_one] at hz
  refine ⟨⟨z, _, hd, by simpa using hz⟩, NumberField.RingOfIntegers.ext ?_⟩
  change z ^ m - z = 1
  linear_combination hz
variable [FiniteDimensional ℚ k] [hP : P.IsMaximal]
lemma fin_res (k : Fld) [FiniteDimensional ℚ k] (P : Ideal AlgebraicIntegers₂) [P.IsMaximal] :
    Finite (𝓞 k ⧸ P.under (𝓞 k)) :=
  haveI := nf k
  Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
lemma one_lt_residueCard₅ (k : Fld) [FiniteDimensional ℚ k] (P : Ideal AlgebraicIntegers₂) [P.IsMaximal] : 1 < qq k P := by
  have := fin_res k P
  have : Nontrivial (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.Quotient.nontrivial_iff.2 (under_max k P).ne_top
  exact Finite.one_lt_card
lemma frob_loc (h : IsFrob k P φ) : φ ∈ TC9.loc k P := haveI := nf k; ⟨frob_Dec h, h.1⟩
lemma ex_frob (k : Fld) [FiniteDimensional ℚ k] (P : Ideal AlgebraicIntegers₂) [P.IsMaximal] : ∃ φ, IsFrob k P φ :=
  haveI := nf k; exists_frob k P
lemma isDeg_iff (h : IsFrob k P φ) : IsDeg k P g n ↔ (φ ^ n)⁻¹ * g ∈ InertiaSubgroupOver k P := by
  have hl := frob_loc h
  have key : ∀ a b : ℕ, (∀ x : AlgebraicIntegers₂, (g • x) ^ qq k P ^ b - x ^ qq k P ^ a ∈ P) ↔
      (φ ^ ((a : ℤ) - b))⁻¹ * g ∈ Ine P := fun a b => by
    have e : (φ ^ ((a : ℤ) - b))⁻¹ * g = (φ ^ a)⁻¹ * (φ ^ b * g) := by
      rw [← zpow_natCast, ← zpow_natCast]; group
    rw [e, mem_Ine]
    refine forall_congr' fun x => ?_
    rw [← smul_mem_iff_of_Dec (pow_mem (loc_Dec hl) a) (_ • x - x), smul_sub, mul_smul, smul_inv_smul, mul_smul,
      ← Ideal.Quotient.eq, ← Ideal.Quotient.eq, frob_pow h, frob_pow h, map_pow, map_pow]
    rfl
  constructor
  · rintro ⟨hg, a, b, rfl, e⟩
    exact ⟨(key a b).1 e, (Gal k).mul_mem (inv_mem (zpow_mem h.1 _)) hg⟩
  · intro hg
    refine ⟨by simpa using mul_mem (zpow_mem h.1 n) (mem_gal_of_mem_inertiaSubgroupOver hg), n.toNat, (-n).toNat, by omega, ?_⟩
    rw [key, show ((n.toNat : ℤ) - (-n).toNat) = n by omega]; exact hg.1
lemma frob_iff : IsFrob k P g ↔ IsDeg k P g 1 := by
  refine ⟨fun h => (isDeg_iff h).2 (by simp), fun h => ?_⟩
  obtain ⟨φ, hφ⟩ := ex_frob k P
  refine ⟨h.1, fun x => ?_⟩
  have := (smul_mem_iff_of_Dec (frob_loc hφ).1 _).2 (((isDeg_iff hφ).1 h).1 x)
  rw [zpow_one, smul_sub, mul_smul, smul_inv_smul] at this
  simpa [-Nat.card_eq_zero_of_infinite] using P.add_mem this (hφ.2 x)
lemma eq_zero_of_frobenius_pow_mem_inertia (h : IsFrob k P φ) (hn : φ ^ n ∈ Ine P) : n = 0 := by
  have : ∀ m : ℕ, φ ^ m ∈ Ine P → m = 0 := fun m hm => by
    by_contra h0
    obtain ⟨z, hz⟩ := exists_artinSchreier_pow_sub_self_eq_one (Nat.one_lt_pow h0 (one_lt_residueCard₅ k P))
    have h1 := frob_pow h m z
    rw [Ideal.Quotient.eq.2 (hm z), ← map_pow, eq_comm, Ideal.Quotient.eq] at h1
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (hz ▸ h1))
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact_mod_cast this m (by simpa using hn)
  · simpa using this m (by simpa using hn)
lemma IsDeg.mul {h : G} {m : ℤ} (a : IsDeg k P g n) (b : IsDeg k P h m) : IsDeg k P (g * h) (n + m) := by
  obtain ⟨φ, hφ⟩ := ex_frob k P
  rw [isDeg_iff hφ] at a b ⊢
  have := mul_mem (conj_mem_inertiaSubgroupOver (zpow_mem (frob_loc hφ) m) a) b
  convert this using 1; group
lemma IsDeg.inv (a : IsDeg k P g n) : IsDeg k P g⁻¹ (-n) := by
  obtain ⟨φ, hφ⟩ := ex_frob k P
  rw [isDeg_iff hφ] at a ⊢
  have := conj_II' (zpow_mem (frob_loc hφ) n) (inv_mem a)
  convert this using 1; group
lemma isDeg_zero : IsDeg k P g 0 ↔ g ∈ InertiaSubgroupOver k P := by
  obtain ⟨φ, hφ⟩ := ex_frob k P
  simp [isDeg_iff hφ]
lemma IsDeg.uniq {m : ℤ} (a : IsDeg k P g n) (b : IsDeg k P g m) : n = m := by
  obtain ⟨φ, hφ⟩ := ex_frob k P
  rw [isDeg_iff hφ] at a b
  have := eq_zero_of_frobenius_pow_mem_inertia (n := m - n) hφ (by
    convert mem_inertia_of_mem_inertiaSubgroupOver (mul_mem a (inv_mem b)) using 1; group)
  omega
lemma IsDeg.deg_eq (a : IsDeg k P g n) : deg k P g = n :=
  (Classical.epsilon_spec (p := IsDeg k P g) ⟨n, a⟩).uniq a
lemma mem_localWeilGroup_iff : g ∈ WW k P ↔ ∃ n, IsDeg k P g n := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact ⟨1, frob_iff.1 hx⟩
    | one => exact ⟨0, isDeg_zero.2 (one_mem _)⟩
    | mul x y _ _ a b => exact ⟨_, a.choose_spec.mul b.choose_spec⟩
    | inv x _ a => exact ⟨_, a.choose_spec.inv⟩
  · rintro ⟨n, h⟩
    obtain ⟨φ, hφ⟩ := ex_frob k P
    have h1 : φ ∈ WW k P := Subgroup.subset_closure hφ
    have h2 : φ * ((φ ^ n)⁻¹ * g) ∈ WW k P := Subgroup.subset_closure (frob_iff.2 (by
      rw [isDeg_iff hφ] at h ⊢; simpa using h))
    have := mul_mem (zpow_mem h1 (n - 1)) h2
    convert this using 1; group
lemma isDeg_deg (h : g ∈ WW k P) : IsDeg k P g (deg k P g) := by
  obtain ⟨n, h⟩ := mem_localWeilGroup_iff.1 h; rw [h.deg_eq]; exact h
lemma inertiaSubgroupOver_le_localWeilGroup : InertiaSubgroupOver k P ≤ WW k P := fun _ h => mem_localWeilGroup_iff.2 ⟨0, isDeg_zero.2 h⟩
lemma localWeilGroup_le_decomposition : WW k P ≤ TC9.loc k P := (Subgroup.closure_le _).2 fun _ h => frob_loc h
lemma deg_mul {h : G} (a : g ∈ WW k P) (b : h ∈ WW k P) : deg k P (g * h) = deg k P g + deg k P h :=
  ((isDeg_deg a).mul (isDeg_deg b)).deg_eq
lemma deg_eq_zero_of_mem_inertiaSubgroupOver (h : g ∈ InertiaSubgroupOver k P) : deg k P g = 0 := (isDeg_zero.2 h).deg_eq
lemma deg_frob (h : IsFrob k P g) : deg k P g = 1 := (frob_iff.1 h).deg_eq
omit [FiniteDimensional ℚ k] hP in
lemma frobenius_mem_localWeilGroup (h : IsFrob k P g) : g ∈ WW k P := Subgroup.subset_closure h
lemma deg_eq_zero (h : g ∈ WW k P) : deg k P g = 0 ↔ g ∈ InertiaSubgroupOver k P :=
  ⟨fun e => isDeg_zero.1 (e ▸ isDeg_deg h), deg_eq_zero_of_mem_inertiaSubgroupOver⟩
lemma deg_eq_one (h : g ∈ WW k P) : deg k P g = 1 ↔ IsFrob k P g :=
  ⟨fun e => frob_iff.2 (e ▸ isDeg_deg h), deg_frob⟩
lemma deg_inv (h : g ∈ WW k P) : deg k P g⁻¹ = -deg k P g := (isDeg_deg h).inv.deg_eq
noncomputable def localWeilDegreeHom (k : Fld) [FiniteDimensional ℚ k] (P : Ideal AlgebraicIntegers₂) [P.IsMaximal] :
    WW k P →* Multiplicative ℤ :=
  MonoidHom.mk' (fun w => .ofAdd (deg k P w)) fun a b => congrArg _ (deg_mul a.2 b.2)
lemma deg_zpow (h : g ∈ WW k P) (n : ℤ) : deg k P (g ^ n) = n * deg k P g := by
  have := congrArg Multiplicative.toAdd (map_zpow (localWeilDegreeHom k P) ⟨g, h⟩ n)
  simpa [localWeilDegreeHom] using this
lemma frob_dec (h : IsFrob k P φ) (hg : g ∈ WW k P) : (φ ^ deg k P g)⁻¹ * g ∈ InertiaSubgroupOver k P :=
  (isDeg_iff h).1 (isDeg_deg hg)
lemma frob_Phi (k : Fld) [FiniteDimensional ℚ k] (P : Ideal AlgebraicIntegers₂) [P.IsMaximal] :
    IsFrob k P (Phi k P)⁻¹ := by
  rw [Phi, inv_inv]; exact Classical.epsilon_spec (ex_frob k P)
lemma localWeilGroup_dense_in_decomposition (N : Fld) [FiniteDimensional ℚ N] (hg : g ∈ TC9.loc k P) :
    ∃ w ∈ WW k P, w⁻¹ * g ∈ Gal N := by
  have := nf k
  obtain ⟨φ, hφ⟩ := ex_frob k P
  obtain ⟨j, i, hi, n, hn, rfl⟩ := TB9.cyc (k ⊔ N) le_sup_left hφ hg.2 hg.1
  exact ⟨φ ^ j * i, mul_mem (pow_mem (frobenius_mem_localWeilGroup hφ) j) (inertiaSubgroupOver_le_localWeilGroup hi), by
    rw [inv_mul_cancel_left]; exact Gal_sup_le_right hn⟩
omit [FiniteDimensional ℚ k] hP in
lemma isDeg_smul {s : G} (hs : s ∈ Gal k) : IsDeg k (s • P) g n ↔ IsDeg k P (s⁻¹ * g * s) n := by
  have e : qq k (s • P) = qq k P := by rw [qq, qq, Same.under (k := k) (P := P) ⟨s, hs, rfl⟩]
  refine and_congr ⟨fun h => mul_mem (mul_mem (inv_mem hs) h) hs, fun h => by
    simpa [mul_assoc] using mul_mem (mul_mem hs h) (inv_mem hs)⟩
    (exists_congr fun a => exists_congr fun b => and_congr_right fun _ => ?_)
  simp only [e, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', mul_smul]
  exact ⟨fun h x => by simpa using h (s • x), fun h x => by simpa using h (s⁻¹ • x)⟩
end WeilGroupLocal
end
end ComplementsTheory
