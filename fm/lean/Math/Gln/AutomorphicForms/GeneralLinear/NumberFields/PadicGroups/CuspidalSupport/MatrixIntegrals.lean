import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.CycleBlocksDeterminants

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.SymmetricFunctions (Uni sup dg)
open GeneralLinearForms.GodementJacquet (muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs
open GeneralLinearForms.Main.Top

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' i k l j : ℕ} {t : kv v} (L : Place v)

theorem integral_of_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
    (e : X ≃ₜ Y) {c : ℝ} (hc : 0 ≤ c) (h : μ.map e = ENNReal.ofReal c • ν) (F : Y → ℂ) : ∫ x, F (e x) ∂μ = c * ∫ y, F y ∂ν := by
  rw [← e.measurableEmbedding.integral_map, h, integral_smul_measure, ENNReal.toReal_ofReal hc, real_smul]
theorem integral_left (g : GLv v j) (F : (Fin j → Fin l → kv v) → ℂ) : ∫ x, F (of.symm (g.val * of x)) ∂muM L.μ j l = absDet g (-l) * ∫ x, F x ∂muM L.μ j l := by
  have c (g : GLv v j) : Continuous fun x : Fin j → Fin l → kv v => of.symm (g.val * of x) := continuous_const.matrix_mul continuous_id
  refine (integral_of_map ⟨⟨_, _, fun x => by simp, fun x => by simp⟩, c g, c g⁻¹⟩ (by positivity)
    (((s_GodementJacquet_St_lin _ _ _ _ (s_GodementJacquet_St_lcF2 K v L.μ L.self.haar)).2 j l).2.2.1 g) F).trans ?_
  simp [absDet, Real.rpow_neg]
theorem integral_right (g : GLv v l) (F : (Fin j → Fin l → kv v) → ℂ) : ∫ x, F (of.symm (of x * g.val)) ∂muM L.μ j l = absDet g (-j) * ∫ x, F x ∂muM L.μ j l := by
  have c (g : GLv v l) : Continuous fun x : Fin j → Fin l → kv v => of.symm (of x * g.val) := continuous_id.matrix_mul continuous_const
  refine (integral_of_map ⟨⟨_, _, fun x => by simp, fun x => by simp⟩, c g, c g⁻¹⟩ (by positivity)
    (((s_GodementJacquet_St_lin _ _ _ _ (s_GodementJacquet_St_lcF2 K v L.μ L.self.haar)).2 j l).2.2.2 g) F).trans ?_
  simp [absDet, Real.rpow_neg]
theorem integral_both (g : GLv v j) (g' : GLv v l) (F : (Fin j → Fin l → kv v) → ℂ) :
    ∫ x, F (of.symm (g.val * of x * g'.val)) ∂muM L.μ j l = absDet g (-l) * absDet g' (-j) * ∫ x, F x ∂muM L.μ j l := by
  rw [mul_assoc, ← integral_right, ← integral_left]; rfl
theorem integral_empty (h : j = 0 ∨ l = 0) (F : (Fin j → Fin l → kv v) → ℂ) : ∫ x, F x ∂muM L.μ j l = F 0 := by
  have := L.self.haar
  obtain rfl | rfl := h <;> rw [integral_congr_ae (.of_forall fun x => congrArg F (Subsingleton.elim x 0))] <;> rw [integral_const, muM, Measure.real, Measure.pi_univ] <;> simp
theorem preserving_append {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (m m' : ℕ) : ∃ e : (Fin m → X) × (Fin m' → X) ≃ᵐ (Fin (m + m') → X),
    MeasurePreserving e ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) (Measure.pi fun _ => μ) ∧ ∀ x y, e (x, y) = Fin.append x y :=
  ⟨(MeasurableEquiv.sumPiEquivProdPi fun _ => X).symm.trans (MeasurableEquiv.piCongrLeft (fun _ => X) finSumFinEquiv),
    (measurePreserving_piCongrLeft (fun _ => μ) finSumFinEquiv).comp (measurePreserving_sumPiEquivProdPi_symm fun _ => μ), fun x y => funext fun a => by
      induction a using Fin.addCases <;> simp [MeasurableEquiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi, Equiv.piCongrLeft_apply_eq_cast]⟩
theorem integral_split {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} [SFinite μ] [SFinite ν]
    {e : X × Y ≃ᵐ Z} (h : MeasurePreserving e (μ.prod ν) ρ) {F : Z → ℂ} (hF : Integrable F ρ) :
    ∫ z, F z ∂ρ = ∫ x, ∫ y, F (e (x, y)) ∂ν ∂μ ∧ ∫ z, F z ∂ρ = ∫ y, ∫ x, F (e (x, y)) ∂μ ∂ν :=
  have a := h.integrable_comp_of_integrable hF
  ⟨(h.integral_comp' F).symm.trans (integral_prod _ a), (h.integral_comp' F).symm.trans (integral_prod_symm _ a)⟩
theorem integral_rows {F : (Fin (m + m') → Fin l → kv v) → ℂ} (hF : Integrable F (muM L.μ (m + m') l)) :
    ∫ z, F z ∂muM L.μ (m + m') l = ∫ x, ∫ y, F (Fin.append x y) ∂muM L.μ m' l ∂muM L.μ m l ∧ ∫ z, F z ∂muM L.μ (m + m') l = ∫ y, ∫ x, F (Fin.append x y) ∂muM L.μ m l ∂muM L.μ m' l := by
  have := L.self.haar
  obtain ⟨e, a, b⟩ := preserving_append (Measure.pi fun _ : Fin l => L.μ) m m'
  simpa only [b, muM] using integral_split a hF
theorem integral_cols {F : (Fin j → Fin (m + m') → kv v) → ℂ} (hF : Integrable F (muM L.μ j (m + m'))) :
    ∫ z, F z ∂muM L.μ j (m + m') = ∫ x, ∫ y, F (fun a => Fin.append (x a) (y a)) ∂muM L.μ j m' ∂muM L.μ j m ∧
    ∫ z, F z ∂muM L.μ j (m + m') = ∫ y, ∫ x, F (fun a => Fin.append (x a) (y a)) ∂muM L.μ j m ∂muM L.μ j m' := by
  have := L.self.haar
  obtain ⟨e, a, b⟩ := preserving_append L.μ m m'
  simp only [← b]
  exact integral_split (e := (MeasurableEquiv.arrowProdEquivProdArrow _ _ (Fin j)).symm.trans (MeasurableEquiv.piCongrRight fun _ => e))
    ((measurePreserving_pi _ _ fun _ => a).comp (measurePreserving_arrowProdEquivProdArrow _ _ (Fin j) _ _).symm) hF
theorem norm_append {X : Type} [NormedAddCommGroup X] (x : Fin m → X) (y : Fin m' → X) : ‖Fin.append x y‖ = max ‖x‖ ‖y‖ := eq_of_forall_ge_iff fun r => by
  by_cases h : 0 ≤ r
  · simp [pi_norm_le_iff_of_nonneg h, Fin.forall_fin_add]
  · exact iff_of_false (fun e => h ((norm_nonneg _).trans e)) fun e => h (le_trans (by positivity) e)
theorem norm_cols (x : Fin j → Fin m → kv v) (y : Fin j → Fin m' → kv v) : ‖fun a => Fin.append (x a) (y a)‖ = max ‖x‖ ‖y‖ := eq_of_forall_ge_iff fun r => by
  by_cases h : 0 ≤ r
  · simp [pi_norm_le_iff_of_nonneg h, norm_append, forall_and]
  · exact iff_of_false (fun e => h ((norm_nonneg _).trans e)) fun e => h (le_trans (by positivity) e)
theorem isCompact_ball (r : ℝ) : IsCompact {x : Fin j → Fin l → kv v | ‖x‖ ≤ r} := by simpa [Metric.closedBall] using isCompact_closedBall (0 : Fin j → Fin l → kv v) r
theorem integrable_of_bound {F : (Fin j → Fin l → kv v) → ℂ} (hF : Continuous F) {r : ℝ} (h : ∀ x, F x ≠ 0 → ‖x‖ ≤ r) : Integrable F (muM L.μ j l) :=
  have := Cell.haar L j l
  hF.integrable_of_hasCompactSupport (.intro (isCompact_ball r) fun x => not_imp_comm.1 (h x))
theorem integral_eq_ball {F : (Fin j → Fin l → kv v) → ℂ} {r : ℝ} (h : ∀ x, F x ≠ 0 → ‖x‖ ≤ r) : ∫ x, F x ∂muM L.μ j l = ∫ x in {x | ‖x‖ ≤ r}, F x ∂muM L.μ j l :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun x => not_imp_comm.1 (h x)).symm
theorem integral_ball_add {r : ℝ} {y : Fin j → Fin l → kv v} (hy : ‖y‖ ≤ r) (F : (Fin j → Fin l → kv v) → ℂ) :
    ∫ x in {x | ‖x‖ ≤ r}, F (y + x) ∂muM L.μ j l = ∫ x in {x | ‖x‖ ≤ r}, F x ∂muM L.μ j l := by
  have := Cell.haar L j l
  have a {x y : Fin j → Fin l → kv v} (hy : ‖y‖ ≤ r) (hx : ‖x‖ ≤ r) : ‖y + x‖ ≤ r := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy hx)
  simp only [← integral_indicator (isCompact_ball r).measurableSet]
  rw [← integral_add_left_eq_self (Set.indicator _ F) y]
  congr 1; ext x
  exact if_congr ⟨a hy, fun h => (congrArg _ (neg_add_cancel_left y x)).ge.trans (a ((norm_neg y).trans_le hy) h)⟩ rfl rfl
theorem integral_char (a : (kv v)ˣ) (y : Fin l → Fin j → kv v) : ∫ x in {x | ‖x‖ ≤ ‖a.val‖}, L.ψ (of x * of y).trace ∂muM L.μ j l =
    if ‖y‖ ≤ ‖(L.δ / a).val‖ then (((‖a.val‖ / √‖L.δ.val‖) ^ (j * l) : ℝ) : ℂ) else 0 := by
  have ap := norm_pos_iff.2 a.ne_zero
  rw [Units.val_div_eq_div_val, norm_div]
  split_ifs with h
  · rw [setIntegral_congr_fun (isCompact_ball _).measurableSet (g := fun _ => 1) fun x hx => L.self.eq_one ?_, setIntegral_const, Pairs.volume_ball, real_smul, mul_one]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun c _ => ?_
    exact (entry_mul ap.le ((norm_nonneg _).trans h) (fun b c => (norm_entry x b c).trans hx) (fun b c => (norm_entry y b c).trans h) c c).trans_eq (mul_div_cancel₀ _ ap.ne')
  · simp only [pi_norm_le_iff_of_nonneg (show 0 ≤ ‖L.δ.val‖ / ‖a.val‖ by positivity), le_div_iff₀ ap, ← norm_mul, ← L.self.ker, not_forall] at h
    obtain ⟨b, c, z, hz, h⟩ := h
    have := integral_ball_add L (r := ‖a.val‖) (y := Pi.single c (Pi.single b (z * a))) (by simpa [Pi.norm_single] using mul_le_of_le_one_left ap.le hz) fun x => L.ψ (of x * of y).trace
    simp only [← of_add_of, Matrix.add_mul, trace_add, AddChar.map_add_eq_mul, integral_const_mul, ← single_eq_of_single_single, trace_single_mul] at this
    exact eq_zero_of_mul_eq_self_left (by simpa [mul_comm (y b c), mul_assoc] using h) this
theorem volume_dual (a : (kv v)ˣ) : ‖a.val‖ / √‖L.δ.val‖ * (‖(L.δ / a).val‖ / √‖L.δ.val‖) = 1 := by
  have := norm_pos_iff.2 a.ne_zero
  have := norm_pos_iff.2 L.δ.ne_zero
  rw [Units.val_div_eq_div_val, norm_div, div_mul_div_comm, Real.mul_self_sqrt this.le]; field_simp
theorem ball_act (h : i + j ≤ k ∨ k + l ≤ i) (ht : t ≠ 0) (r : ℝ) : ∃ ν, ∀ W : GLv v n → ℂ, IsCongruenceRightInvariant v t W → ∀ g, ∫ x in {x | ‖x‖ ≤ r}, W (g * put n i k x) ∂muM L.μ j l = act ν W g := by
  obtain ⟨s, s0, s1, s2, -⟩ := exists_small ht ht
  obtain ⟨ν, -, hν⟩ := integral_ball (m := l) L j r s s0
  refine ⟨ν.mapDomain (put n i k), fun W hW g => ?_⟩
  rw [act_mapDomain, ← hν (fun x => W (g * put n i k x)) fun x y _ _ hxy => ?_]
  rw [← smoothOfLevel_iff.1 (smoothOfLevel_mono hW s2) _ (elementaryBlock_mem_Kl h s1 hxy) (_ * put n i k y), mul_assoc, ← elementaryBlock_add h, add_sub_cancel]
theorem level_bounded (ht : t ≠ 0) (r : ℝ) : ∃ t' ≠ 0, ∀ y : GLv v n, (∀ a b, ‖y.val a b‖ ≤ r) → (∀ a b, ‖y⁻¹.val a b‖ ≤ r) → ∀ W, IsCongruenceRightInvariant v t W → IsCongruenceRightInvariant v t' fun g => W (g * y) := by
  obtain ⟨s, s0, s1, s2, -⟩ := exists_small ht ht
  obtain ⟨t', t0, t1⟩ := exists_lt (v := v) (div_pos (norm_pos_iff.2 s0) (by positivity : 0 < |r| * |r| + 1))
  refine ⟨t', t0, fun y h h' W hW => smoothOfLevel_iff.2 fun κ hκ g => ?_⟩
  rw [← smoothOfLevel_iff.1 (smoothOfLevel_mono hW s2) (y⁻¹ * κ * y⁻¹⁻¹) ((mem_Kl s1).2 fun a b => ?_) (g * y)]
  · congr 1; group
  rw [conj_sub, lt_div_iff₀ (by positivity)] at *
  refine (entry_mul (by positivity) (abs_nonneg r) (entry_mul (abs_nonneg r) (norm_nonneg _) (fun a b => (h' a b).trans (le_abs_self r)) hκ.2) (fun a b => (h a b).trans (le_abs_self r)) a b).trans ?_
  nlinarith [norm_nonneg t']
theorem exists_level_mul_elementaryBlock (h : i + j ≤ k ∨ k + l ≤ i) (ht : t ≠ 0) (r : ℝ) : ∃ t' ≠ 0, ∀ x : Fin j → Fin l → kv v, ‖x‖ ≤ r → ∀ W : GLv v n → ℂ, IsCongruenceRightInvariant v t W → IsCongruenceRightInvariant v t' fun g => W (g * put n i k x) :=
  (level_bounded ht (max 1 r)).imp fun _ H => ⟨H.1, fun x hx => H.2 _ (fun a b => (norm_elementaryBlock_le h x a b).trans (max_le_max_left _ hx))
    fun a b => elementaryBlock_neg h x ▸ (norm_elementaryBlock_le h (-x) a b).trans (max_le_max_left _ (by simpa))⟩

end GeneralLinearForms.Deligne
