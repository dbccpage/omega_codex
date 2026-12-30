import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.LocalIntegralCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top
open GeneralLinearForms.ConverseTheoremPreliminaries (nm)
namespace RootExchange₄
open GeneralLinearForms.ReductionTheory (NK MatApi)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff act)
open GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart (gv_up_comm ginf_up_comm)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n p : ℕ} {D : (Ad k)ˣ} {S : Finset (Pl k)}

theorem mellin_differentiable_integrableOn {μ : Measure (G k p)} {B T : Set (G k p)} {F : G k p → ℂ} {K : ℝ} (c : Continuous F) (hB : MeasurableSet B) (hT : μ T < ⊤)
    (h : ∀ g ∈ B, F g ≠ 0 → g ∈ T ∧ ‖F g‖ ≤ K ∧ |lnd g| ≤ 1) :
    Differentiable ℂ (fun s => ∫ g in B, F g * exp (s * lnd g) ∂μ) ∧ ∀ s : ℂ, IntegrableOn (fun g => F g * exp (s * lnd g)) B μ := by
  have H := fun (R : ℝ) (hR : 0 ≤ R) => L_b78.hol (μ.restrict B) F lnd R c.aestronglyMeasurable (reduction_theory_aux_two k p).lnd.1.measurable (by
    refine ((setLIntegral_mono' hB (g := T.indicator fun _ => .ofReal K * .ofReal (Real.exp (R + 1))) fun g hg => ?_).trans
      ((setLIntegral_le_lintegral _ _).trans (lintegral_indicator_const_le _ _))).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hT)
    by_cases e : F g = 0
    · simp [e]
    · obtain ⟨a, b, c⟩ := h g hg e
      rw [Set.indicator_of_mem a, ← ofReal_norm]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal b) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_of_le_one_right (by linarith) c))))
  exact ⟨fun s => (H (|s.re| + 1) (by positivity)).1.differentiableAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (lt_add_one |s.re|)),
    fun s => ((H _ (abs_nonneg _)).2 s le_rfl).1⟩

theorem nz {B : Set (G k p)} {F : G k p → ℂ} (c : Continuous F) (hB : IsClopen B) (i : IntegrableOn F B (qm k p 0)) (h : ∀ g ∈ B, 0 ≤ (F g).re)
    (h1 : IsInvariantRationalUnipotentFromRow 0 (B.indicator F)) (h2 : 1 ∈ B) (h3 : F 1 = 1) : ∫ g in B, F g ∂qm k p 0 ≠ 0 := fun e => by
  have mB := hB.isOpen.measurableSet
  have c1 : Continuous fun g => ENNReal.ofReal (B.indicator F g).re := ENNReal.continuous_ofReal.comp (continuous_re.comp (hB.continuous_indicator c))
  have i1 := (integrable_indicator_iff mB).2 i
  rw [← integral_indicator mB] at e
  have e1 := (integral_eq_zero_iff_of_nonneg (fun g => show 0 ≤ (B.indicator F g).re by
    by_cases d : g ∈ B
    · rw [Set.indicator_of_mem d]; exact h g d
    · simp [d]) i1.re).1 ((integral_re i1).trans (by rw [e]; rfl))
  have e2 := (reduction_theory_quotient_measure k p 0).2.2.1 _ c1.measurable
  rw [lintegral_congr_ae (μ := qm k p 0) (g := 0) (e1.mono fun g a => by simp only [h1 _ g (Subtype.prop _), show (B.indicator F g).re = 0 from a]; simp), lintegral_zero_fun,
    lintegral_eq_zero_iff c1.measurable] at e2
  simpa [h2, h3] using congrFun ((c1.ae_eq_iff_eq _ continuous_const).1 e2) 1

theorem measure_conj_support_lt_top (t : Fin p → (Ad k)ˣ) (C : ℝ) : qm k p 0 {g | ∃ y, Uni y ∧ y * ((dg t)⁻¹ * g * dg t) ∈ BoundedEntriesSet₂ C} < ⊤ := by
  obtain ⟨a, b⟩ := reduction_theory_aux_four k p
  obtain ⟨b1, b2⟩ := b C
  set T : Set (G k p) := {g | ∃ y, Uni y ∧ y * g ∈ BoundedEntriesSet₂ C}
  have mf : Measurable (T.indicator (1 : G k p → ℝ≥0∞)) := measurable_one.indicator b1
  have iz : IsInvariantUnipotentTrivialColumns 0 (T.indicator (1 : G k p → ℝ≥0∞)) := fun y g hy => if_congr ⟨fun ⟨z, c, d⟩ => ⟨_, TestFunctionGauge.uni_mul reductionTheory_matrix_holds _ _ c hy.1, by rwa [mul_assoc]⟩,
    fun ⟨z, c, d⟩ => ⟨_, TestFunctionGauge.uni_mul reductionTheory_matrix_holds _ _ c (TestFunctionGauge.uni_inv reductionTheory_matrix_holds _ hy.1), by simpa using d⟩⟩ rfl rfl
  have e := (reduction_theory_right_statement k p 0 (fun g => T.indicator 1 (dg t⁻¹ * g)) (mf.comp (continuous_const_mul _).measurable)
    fun γ g hγ => EulerFactorisationNonvanishing.inv_rat (reductionTheory_matrix_holds _ _) (reductionTheory_matrix_holds _ _) _ iz hγ g).1 (dg t)
  rw [a _ _ mf iz, lintegral_indicator_one b1] at e
  refine lt_of_eq_of_lt ((lintegral_indicator_one (((continuous_const_mul (dg t)⁻¹).mul (continuous_const (y := dg t))).measurable b1)).symm.trans (Eq.trans ?_ e))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top b2)
  simp only [← mul_assoc]; rfl

def BB (n : ℕ) (D : (Ad k)ˣ) : Set (G k (n + 1)) := {g | ∀ v, NK v ((dd n D)⁻¹ * g * dd n D)}
theorem ginf_dd_eq_one (hD : IsDif D) : glInfiniteComponent (dd n D) = 1 := (((reductionTheory_matrix_holds _ _).map _ pinf).2.2.1 _).trans (by
  rw [← RankinSelbergUnfoldingValue.diagonal_unit_one_of_commRing]; congr 1; funext i; exact Units.ext (by simp [hD.1]))
theorem isClopen_supportSet : IsClopen (BB n D) := by
  simpa [BB] using (s_RankinSelbergIntegrals_unipotentCompactSetClopen k (n + 1) ∅).preimage (((continuous_const_mul (dd n D)⁻¹)).mul (continuous_const (y := dd n D)))
theorem unipotent_mul_mem_supportSet {y g} (h : Uni y) (e : g ∈ BB n D) : y * g ∈ BB n D := fun v => by
  convert unipotentCompact_unipotent_mul₂ (unipotent_conj_diagonal (fun i => D ^ (n - i.val)) h).1 (e v) using 1; unfold dd; group
theorem decomposition_of_mem_supportSet (hD : IsDif D) {g} (e : g ∈ BB n D) : ∃ y κ, Uni y ∧ glInfiniteComponent y = 1 ∧ glInfiniteComponent κ = 1 ∧ (∀ v, gv v κ ∈ KO v (n + 1)) ∧ g = y * (jE (glInfiniteComponent g) * (dd n D * κ * (dd n D)⁻¹)) := by
  obtain ⟨y, κ, a, b, c, d, f⟩ := dec e
  refine ⟨_, κ, (unipotent_conj_diagonal (fun i => D ^ (n - i.val)) a).2, by simp [b], c, d, ?_⟩
  rw [show glInfiniteComponent ((dd n D)⁻¹ * g * dd n D) = glInfiniteComponent g by simp [ginf_dd_eq_one hD]] at f
  rw [← mul_assoc (jE _), ← mul_assoc (jE _), ← commute_archEmbedding (ginf_dd_eq_one hD)]
  refine Eq.trans (by group) ((congrArg (dd n D * · * (dd n D)⁻¹) f).trans ?_)
  unfold dd; group
theorem unit_off (hD : IsDif D) (un : IsUnramifiedCharacterOff (1 : k) S) {v} (hv : v ∉ S) (i : Fin (n + 1)) : ‖pv v (D ^ (n - i.val)).val‖ = 1 := by
  simp [← un.2 D hD v hv]
theorem differentConj_mem_maximalCompact (hD : IsDif D) (un : IsUnramifiedCharacterOff (1 : k) S) {v} (hv : v ∉ S) {κ} (h : gv v κ ∈ KO v (n + 1)) : gv v (dd n D * κ * (dd n D)⁻¹) ∈ KO v (n + 1) := by
  have : gv v (dd n D) ∈ KO v (n + 1) := gv_dd_eq_dg_pow v D ▸ diagonal_mem_maximalCompact₄ fun i => by simpa using unit_off hD un hv i
  simpa using mul_mem (mul_mem this h) (inv_mem this)

variable (hD : IsDif D) (un : IsUnramifiedCharacterOff (1 : k) S) (h : n + 1 ≤ m) {η α} {φ : AdelicBoundedContinuous k (m + 1)} (V : TestSpaceConditions D η S α φ)
include V
theorem nk_conj_dd_of_co_ne_zero {g : G k (n + 1)} (ne : co 1 0 φ (up (h.trans m.le_succ) g) ≠ 0) {v} (hv : v ∈ S) : NK v ((dd n D)⁻¹ * g * dd n D) := by
  have u := fun x => (((reductionTheory_matrix_holds (v.adicCompletion k) (m + 1)).reductionTheoryField1.2 _ _ h m.le_succ).1 x)
  obtain ⟨y, a, κ, b, e⟩ := (V.nor v hv).2 _ (up h (gv v g)) ((gv_up_comm reductionTheory_matrix_holds _ v g).trans (u _).symm) ne
  refine exists_unipotent_mul_mem_maximalCompact (h.trans m.le_succ) (unipotent_conj_diagonal (fun i => Units.map (pv v).toMonoidHom D ^ (m - i.val))
    (TestFunctionGauge.uni_inv reductionTheory_matrix_holds _ ((uni_up m.le_succ).2 a))).1 ?_
  have f := upperEmbedding_conj_diagonal (h.trans m.le_succ) (Units.map (pv v).toMonoidHom D) (gv v ((dd n D)⁻¹ * g * dd n D))
  rw [← gv_dd_eq_dg_pow, ← gv_dd_eq_dg_pow, ← map_mul, ← map_inv, ← map_mul, show dd n D * ((dd n D)⁻¹ * g * dd n D) * (dd n D)⁻¹ = g by group, ← u, e, mul_left_inj] at f
  rw [← gv_dd_eq_dg_pow, mul_assoc, ← f]
  convert upperEmbedding_mem_maximalCompact m.le_succ b using 1; group
include hD un
theorem fix_up {κ : G k (n + 1)} (a : glInfiniteComponent κ = 1) (b : ∀ v, gv v κ ∈ KO v (n + 1)) (g) : φ (g * up (h.trans m.le_succ) (dd n D * κ * (dd n D)⁻¹)) = φ g := by
  refine fix_all φ.continuous (fun v hv => (V.mem.2.2 v hv).2.1) (by rw [ginf_up_comm reductionTheory_matrix_holds]; simp [a]) (fun v hv => ?_) (fun v hv g => ?_) g
  · rw [gv_up_comm reductionTheory_matrix_holds]; exact upperEmbedding_mem_maximalCompact _ (differentConj_mem_maximalCompact hD un hv (b v))
  · rw [gv_up_comm reductionTheory_matrix_holds, map_mul (gv v), map_mul (gv v), map_inv (gv v), gv_dd_eq_dg_pow, upperEmbedding_conj_diagonal, ← gv_dd_eq_dg_pow, ← conj_jFin₂, ← ((reductionTheory_matrix_holds _ (m + 1)).reductionTheoryField1.2 _ _ h m.le_succ).1]
    exact (V.nor v hv).1 _ (upperEmbedding_mem_maximalCompact h (b v)) g
theorem supp (pr : ∀ v ∉ S, (α v).prod ≠ 0) {g : G k (n + 1)} (ne : co 1 0 φ (up (h.trans m.le_succ) g) ≠ 0)
    (e : (∀ v ∉ S, NK v g) ∨ 0 ≤ lnd g ∧ lnd (jE (glInfiniteComponent g) : G k (n + 1)) ≤ 1 / 2) : g ∈ BB n D := by
  have o := fun v hv => det_off un h V.mem.1.1 hv (V.mem.2.2 v hv) (pr v hv) ne
  replace e : ∀ v ∉ S, NK v g := e.elim id fun e w hw => (o w hw).resolve_right fun c => by
    have := lnd_le_ginf_add_log_det (g := g) (fun v => ?_) w
    · have l := Real.log_le_log (norm_pos_iff.2 (gv w g).det_ne_zero) c
      rw [one_div, Real.log_inv] at l
      linarith [Real.log_two_gt_d9, e.1, e.2]
    by_cases d : v ∈ S
    · have := norm_det_of_unipotentCompact (nk_conj_dd_of_co_ne_zero h V ne d)
      rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, det_units_conj'] at this
      exact this.le
    · exact (o v d).elim (fun e => (norm_det_of_unipotentCompact e).le) fun e => e.trans (by norm_num)
  intro v
  by_cases d : v ∈ S
  exacts [nk_conj_dd_of_co_ne_zero h V ne d, (nk_conj_dg (unit_off hD un d) (e v d)).1]
omit V
theorem nk_of_mem_BB {g} (e : g ∈ BB n D) (v) (hv : v ∉ S) : NK v g := by
  convert (nk_conj_dg (unit_off hD un hv) (e v)).2 using 1; unfold dd; group
omit hD un
theorem norm_lastRow_component {y κ : G k (n + 1)} (a : Uni y) (x v i) : ‖pv v ((lastRow₄ (y * (jE x * (dd n D * κ * (dd n D)⁻¹))) - lastRow₄ 1 : Fin (n + 1) → Ad k) i)‖ =
    ‖pv v (D⁻¹).val‖ ^ (n - i.val) * ‖(gv v κ).val (Fin.last n) i - if i = Fin.last n then 1 else 0‖ := by
  have e : ∀ g : G k (n + 1), pv v (lastRow₄ g i) = (gv v g).val (Fin.last n) i := fun g => by rw [lastRow₄, NearIdentityTestVectors.lst_eq_apply_last₂]; rfl
  rw [lastRow_unipotent_mul₃ a, Pi.sub_apply, map_sub, e, e, map_mul, ((adelicAnalysis_aux_three_holds k _).jE x).2, one_mul, map_mul, map_mul, map_inv, gv_dd_eq_dg_pow, conj_diagonal_apply₂, map_one, ← norm_pow, ← norm_mul, mul_sub]
  by_cases d : i = Fin.last n
  · simp [d]
  · simp [d, Matrix.one_apply, Ne.symm d]

end RootExchange₄
end GeneralLinearForms.Growth
