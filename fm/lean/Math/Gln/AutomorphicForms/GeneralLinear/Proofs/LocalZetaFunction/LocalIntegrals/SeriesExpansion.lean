import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TruncatedZetaOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntegralSeriesExpansion
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open Matrix GeneralLinearForms.GodementJacquet
open scoped Topology

theorem ljC (hbas : AdelicAnalysis.St_bas) (hcmp : AdelicAnalysis.St_cmp) {k : Type} [Field k] [NumberField k] (v : Pl k) (n : ℕ) (t : v.adicCompletion k) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (ht : t ≠ 0)
    (hF : HasLevelAlong v (MonoidHom.id _) t F) : IsLocallyConstant F := by
  have um : ∀ x y : v.adicCompletion k, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := fun x y => (((hbas k).nrm v x).2.2 y).2
  have hn : 0 < ‖t‖ := norm_pos_iff.2 ht
  have hε : 0 < min ‖t‖ 1 := lt_min hn one_pos
  have cv : Continuous fun κ : GL (Fin n) (v.adicCompletion k) => (κ.val : Matrix (Fin n) (Fin n) (v.adicCompletion k)) := Units.continuous_val
  have ci : Continuous fun κ : GL (Fin n) (v.adicCompletion k) => (κ⁻¹.val : Matrix (Fin n) (Fin n) (v.adicCompletion k)) := Units.continuous_coe_inv
  have c1 : ∀ a b : Fin n, Continuous fun κ : GL (Fin n) (v.adicCompletion k) => (κ.val - 1) a b := fun a b => by
    show Continuous fun κ : GL (Fin n) (v.adicCompletion k) => κ.val a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b
    exact (cv.matrix_elem a b).sub continuous_const
  have c2 : ∀ a b : Fin n, Continuous fun κ : GL (Fin n) (v.adicCompletion k) => (κ⁻¹.val - 1) a b := fun a b => by
    show Continuous fun κ : GL (Fin n) (v.adicCompletion k) => κ⁻¹.val a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b
    exact (ci.matrix_elem a b).sub continuous_const
  have hnb : ∀ᶠ κ in 𝓝 (1 : GL (Fin n) (v.adicCompletion k)), κ ∈ PrincipalCongruenceSubgroup₉ v n t := by
    have e1 : ∀ a b : Fin n, ∀ᶠ κ in 𝓝 (1 : GL (Fin n) (v.adicCompletion k)), ‖(κ.val - 1) a b‖ ≤ min ‖t‖ 1 := fun a b => by
      have := (c1 a b).continuousAt.preimage_mem_nhds (x := 1) (by simpa using Metric.closedBall_mem_nhds (0 : v.adicCompletion k) hε)
      filter_upwards [this] with κ hκ
      simpa using hκ
    have e2 : ∀ a b : Fin n, ∀ᶠ κ in 𝓝 (1 : GL (Fin n) (v.adicCompletion k)), ‖(κ⁻¹.val - 1) a b‖ ≤ 1 := fun a b => by
      have := (c2 a b).continuousAt.preimage_mem_nhds (x := 1) (by simpa using Metric.closedBall_mem_nhds (0 : v.adicCompletion k) one_pos)
      filter_upwards [this] with κ hκ
      simpa using hκ
    have E1 := Filter.eventually_all.2 fun a => Filter.eventually_all.2 (e1 a)
    have E2 := Filter.eventually_all.2 fun a => Filter.eventually_all.2 (e2 a)
    filter_upwards [E1, E2] with κ h1 h2
    have int : ∀ (A : Matrix (Fin n) (Fin n) (v.adicCompletion k)), (∀ a b, ‖(A - 1) a b‖ ≤ 1) → ∀ a b, ‖A a b‖ ≤ 1 := fun A hA a b => by
      have e : A a b = (A - 1) a b + (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b := by simp
      rw [e]
      refine le_trans (um _ _) (max_le (hA a b) ?_)
      rw [Matrix.one_apply]; split_ifs <;> simp
    exact ⟨((hcmp k n).ko v κ).2 fun a b => ⟨int _ (fun a b => le_trans (h1 a b) (min_le_right _ _)) a b, int κ⁻¹.val h2 a b⟩,
      fun a b => le_trans (h1 a b) (min_le_left _ _)⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous fun y : GL (Fin n) (v.adicCompletion k) => x⁻¹ * y := continuous_const.mul continuous_id
  have : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ PrincipalCongruenceSubgroup₉ v n t := by
    have h1 : Filter.Tendsto (fun y : GL (Fin n) (v.adicCompletion k) => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
      have := hc.tendsto x
      rwa [inv_mul_cancel] at this
    exact h1.eventually hnb
  filter_upwards [this] with y hy
  have := hF _ hy x
  simpa using this

theorem measurable_extendByZero_of_level (hbas : AdelicAnalysis.St_bas) (hcmp : AdelicAnalysis.St_cmp) {k : Type} [Field k] [NumberField k] (v : Pl k) [ProperSpace (v.adicCompletion k)] (n : ℕ) (t : v.adicCompletion k) (f : GL (Fin n) (v.adicCompletion k) → ℂ) (ht : t ≠ 0)
    (hf : HasLevelAlong v (MonoidHom.id _) t f) : Measurable (ex0 f) := by
  have hloc := ljC hbas hcmp v n t f ht hf
  intro S _
  have hdet : Continuous fun x : Mx n (v.adicCompletion k) => (of x).det := Continuous.matrix_det continuous_id
  have hU : IsOpen {x : Mx n (v.adicCompletion k) | IsUnit (of x)} := by
    have : {x : Mx n (v.adicCompletion k) | IsUnit (of x)} = (fun x : Mx n (v.adicCompletion k) => (of x).det) ⁻¹' {0}ᶜ := by
      ext x; simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rw [this]; exact isOpen_compl_singleton.preimage hdet
  let σ : {x : Mx n (v.adicCompletion k) // IsUnit (of x)} → GL (Fin n) (v.adicCompletion k) := fun x => x.2.unit
  have hσ : Continuous σ := by
    refine Units.continuous_iff.2 ⟨continuous_subtype_val, ?_⟩
    have e : (fun x : {x : Mx n (v.adicCompletion k) // IsUnit (of x)} => ((σ x)⁻¹ : GL (Fin n) (v.adicCompletion k)).val) = fun x => ((of x.1).det)⁻¹ • (of x.1).adjugate := by
      funext x
      rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
      rfl
    show Continuous fun x : {x : Mx n (v.adicCompletion k) // IsUnit (of x)} => ((σ x)⁻¹ : GL (Fin n) (v.adicCompletion k)).val
    rw [e]
    refine Continuous.smul ((hdet.comp continuous_subtype_val).inv₀ fun x => ?_) (Continuous.matrix_adjugate continuous_subtype_val)
    exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 x.2)
  have hV : IsOpen (Subtype.val '' (σ ⁻¹' (f ⁻¹' S))) := hU.isOpenMap_subtype_val _ ((hloc S).preimage hσ)
  have hsplit : ex0 f ⁻¹' S = Subtype.val '' (σ ⁻¹' (f ⁻¹' S)) ∪ (if (0 : ℂ) ∈ S then {x : Mx n (v.adicCompletion k) | IsUnit (of x)}ᶜ else ∅) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    by_cases h : IsUnit (of x)
    · have e : ex0 f x = f h.unit := by simp only [ex0, dif_pos h]
      rw [e]
      constructor
      · intro hx; exact Or.inl ⟨h, hx⟩
      · rintro (⟨_, hx⟩ | hx)
        · exact hx
        · split_ifs at hx
          · exact absurd h hx
          · exact absurd hx (Set.notMem_empty _)
    · have e : ex0 f x = 0 := by simp only [ex0, dif_neg h]
      rw [e]
      constructor
      · intro hx; right; rw [if_pos hx]; exact h
      · rintro (⟨h', _⟩ | hx)
        · exact absurd h' h
        · by_contra h0; rw [if_neg h0] at hx; exact hx
  rw [hsplit]
  refine hV.measurableSet.union ?_
  split_ifs
  · exact hU.measurableSet.compl
  · exact MeasurableSet.empty

theorem norm_det_le_pow_of_ultrametric {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ} (x : Matrix (Fin n) (Fin n) K) (R : ℝ) (hR : 0 ≤ R) (hx : ∀ a b, ‖x a b‖ ≤ R) : ‖x.det‖ ≤ R ^ n := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hR n) fun σ _ => ?_
  have h1 : ‖Equiv.Perm.sign σ • ∏ i, x (σ i) i‖ = ‖∏ i, x (σ i) i‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [h1, norm_prod]
  calc ∏ i, ‖x (σ i) i‖ ≤ ∏ _i : Fin n, R := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hx _ _
    _ = R ^ n := by simp

theorem main : AdelicAnalysis.St_bas → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.ZetaIntegrandIntegrable → St_ser := by
  intro hbas _ _ hcmp hq hlc _ k _ _ v n μ _ H _ j Φ t C ht hLj hC Ψ hΨ
  have B := hbas k
  haveI : ProperSpace (v.adicCompletion k) := (hlc k v).1
  haveI : IsUltrametricDist (v.adicCompletion k) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ((B.nrm v x).2.2 y).2
  have hq1 : 1 < q v := by have := (hq k).1 v; linarith
  have hq0 : 0 < q v := by linarith
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 1)
  obtain ⟨R, hR⟩ := hΨ.2.isCompact.isBounded.subset_closedBall (0 : Mx n (v.adicCompletion k))
  set R' := max R 1 with hR'
  have hR1 : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have out : ∀ x : Mx n (v.adicCompletion k), R' < ‖x‖ → Ψ x = 0 := fun x hx => by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := hR h
    rw [mem_closedBall_zero_iff] at this
    have := le_max_left R 1
    linarith
  have ent : ∀ (y : Mx n (v.adicCompletion k)) a b, ‖y a b‖ ≤ ‖y‖ := fun y a b => le_trans (norm_le_pi_norm (y a) b) (norm_le_pi_norm y a)
  have dle : ∀ x : Mx n (v.adicCompletion k), Ψ x ≠ 0 → ‖(of x).det‖ ≤ R' ^ n := fun x hx => by
    have hxR : ‖x‖ ≤ R' := by by_contra h; exact hx (out x (not_le.1 h))
    exact norm_det_le_pow_of_ultrametric (of x) R' hR1.le fun a b => le_trans (ent x a b) hxR
  have nv : ∀ (x : Mx n (v.adicCompletion k)) (e : ℤ), Valued.v (of x).det = WithZero.exp (-e) ↔ ‖(of x).det‖ = q v ^ (-e) := fun x e => (B.nrm v _).2.1 e
  refine ⟨?_, fun s g hs => ?_⟩
  · obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (R' ^ n) hq1
    refine ⟨-(N : ℤ), fun e he => funext fun x => ?_⟩
    simp only [restrictToDetValuation, Pi.zero_apply]
    split_ifs with h
    · by_contra hx
      have h1 := dle x hx
      rw [(nv x e).1 h] at h1
      have h2 : q v ^ (N : ℤ) ≤ q v ^ (-e) := zpow_le_zpow_right₀ hq1.le (by omega)
      rw [zpow_natCast] at h2
      linarith
    · rfl
  set f : GL (Fin n) (v.adicCompletion k) → ℂ := fun y => Φ (g * j y) with hf
  have hfL : HasLevelAlong v (MonoidHom.id _) t f := fun κ hκ y => by
    show Φ (g * j (y * κ)) = Φ (g * j y)
    rw [map_mul, ← mul_assoc]; exact hLj κ hκ _
  have hE := measurable_extendByZero_of_level hbas hcmp v n t f ht hfL
  have hEb : ∀ x, ‖ex0 f x‖ ≤ C := fun x => by
    unfold ex0; split_ifs
    · exact hC _
    · rw [norm_zero]; exact hC0
  set w : ℂ := s - (n + 1) / 2 with hw
  have hwre : 0 ≤ w.re := by
    have : w.re = s.re - ((n : ℝ) + 1) / 2 := by simp [hw]
    rw [this]; linarith
  have hdetc : Continuous fun x : Mx n (v.adicCompletion k) => ‖(of x).det‖ := (Continuous.matrix_det continuous_id).norm
  set Gf : Mx n (v.adicCompletion k) → ℂ := fun x => ex0 f x * Ψ x * exp (w * Real.log ‖(of x).det‖) with hG
  have hGm : Measurable Gf := by
    refine (hE.mul hΨ.1.continuous.measurable).mul (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp (Real.measurable_log.comp hdetc.measurable))))
  obtain ⟨P, hP⟩ := hΨ.2.exists_bound_of_continuous hΨ.1.continuous
  have hP0 : 0 ≤ P := le_trans (norm_nonneg _) (hP 0)
  have hGb : ∀ x, ‖Gf x‖ ≤ (tsupport Ψ).indicator (fun _ => C * P * Real.exp (w.re * Real.log (R' ^ n))) x := fun x => by
    by_cases hx : Ψ x = 0
    · have : Gf x = 0 := by simp only [hG, hx, mul_zero, zero_mul]
      rw [this, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) x
    · rw [Set.indicator_of_mem (subset_tsupport _ hx)]
      by_cases hu : IsUnit (of x)
      · have hd0 : 0 < ‖(of x).det‖ := norm_pos_iff.2 (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 hu))
        simp only [hG]
        rw [norm_mul, norm_mul, Complex.norm_exp]
        have e1 : (w * (Real.log ‖(of x).det‖ : ℂ)).re = w.re * Real.log ‖(of x).det‖ := by simp
        rw [e1]
        refine mul_le_mul (mul_le_mul (hEb x) (hP x) (norm_nonneg _) hC0) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.log_le_log hd0 (dle x hx)) hwre)) (Real.exp_pos _).le (mul_nonneg hC0 hP0)
      · have : Gf x = 0 := by simp only [hG, ex0, dif_neg hu, zero_mul]
        rw [this, norm_zero]; positivity
  haveI s1 : SigmaFinite μ := inferInstance
  haveI s2 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin n => μ) := inferInstance
  haveI s3 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => μ) := inferInstance
  have hGi : Integrable Gf (muM μ n n) := by
    refine Integrable.mono' ?_ hGm.aestronglyMeasurable (Eventually.of_forall hGb)
    rw [integrable_indicator_iff hΨ.2.isCompact.isClosed.measurableSet]
    refine integrableOn_const ?_
    unfold muM; exact hΨ.2.isCompact.measure_lt_top.ne
  set Sd : ℤ → Set (Mx n (v.adicCompletion k)) := fun e => {x | Valued.v (of x).det = WithZero.exp (-e)} with hSd
  have hSm : ∀ e, MeasurableSet (Sd e) := fun e => by
    have : Sd e = (fun x : Mx n (v.adicCompletion k) => ‖(of x).det‖) ⁻¹' {q v ^ (-e)} := by ext x; exact nv x e
    rw [this]; exact hdetc.measurable (measurableSet_singleton _)
  have hSdj : Pairwise (Function.onFun Disjoint Sd) := fun e e' hne => Set.disjoint_left.2 fun x h1 h2 => hne (by
    have h3 : WithZero.exp (-e) = WithZero.exp (-e') := (h1 : Valued.v (of x).det = _).symm.trans h2
    have := WithZero.exp_injective h3
    omega)
  have hsum := hasSum_integral_iUnion hSm hSdj hGi.integrableOn
  have hU : ∫ x in ⋃ e, Sd e, Gf x ∂muM μ n n = LocalGodementJacquetZeta μ j Ψ Φ s g := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rfl
    · intro x hx
      have hu : ¬ IsUnit (of x) := fun hu => hx (Set.mem_iUnion.2 ⟨-WithZero.log (Valued.v (of x).det), by
        show Valued.v (of x).det = WithZero.exp (- -WithZero.log (Valued.v (of x).det))
        rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 hu)))]⟩)
      simp only [hG, ex0, dif_neg hu, zero_mul]
  rw [hU] at hsum
  have hterm : (fun e : ℤ => exp (-(s - (n + 1) / 2) * e * Real.log (q v)) * LocalMatrixIntegral μ j (restrictToDetValuation e Ψ) Φ g) = fun e => ∫ x in Sd e, Gf x ∂muM μ n n := by
    funext e
    have h1 : ∫ x in Sd e, Gf x ∂muM μ n n = ∫ x in Sd e, exp (-(s - (n + 1) / 2) * e * Real.log (q v)) * (ex0 f x * Ψ x) ∂muM μ n n := by
      refine setIntegral_congr_fun (hSm e) fun x hx => ?_
      have hx' : ‖(of x).det‖ = q v ^ (-e) := (nv x e).1 hx
      simp only [hG]
      rw [hx', Real.log_zpow, mul_comm (ex0 f x * Ψ x)]
      congr 2
      push_cast; ring
    have h2 : LocalMatrixIntegral μ j (restrictToDetValuation e Ψ) Φ g = ∫ x in Sd e, ex0 f x * Ψ x ∂muM μ n n := by
      rw [← integral_indicator (hSm e)]
      unfold LocalMatrixIntegral
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Sd e
      · rw [Set.indicator_of_mem hx]
        have hx' : Valued.v (of x).det = WithZero.exp (-e) := hx
        simp only [restrictToDetValuation, if_pos hx']; rfl
      · rw [Set.indicator_of_notMem hx]
        have hx' : ¬ Valued.v (of x).det = WithZero.exp (-e) := hx
        simp only [restrictToDetValuation, if_neg hx', mul_zero]
    rw [h1, h2, integral_const_mul]
  rw [hterm]
  exact hsum

end GeneralLinearForms.Proofs₂.LocalIntegralSeriesExpansion
