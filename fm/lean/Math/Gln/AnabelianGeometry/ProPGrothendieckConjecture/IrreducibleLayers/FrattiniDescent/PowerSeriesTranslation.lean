import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.PointExpansion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.IR
open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {I J : Type}
theorem norm_sub_one_lt_one_of_pow_prime_pow_eq_one₆ {c : ℂ_[p]} {n : ℕ} (h : c ^ p ^ n = 1) : ‖c - 1‖ < 1 := HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (e := n) (by simp [h])
theorem norm_eq_one_of_norm_sub_one_lt_one {c : ℂ_[p]} (h : ‖c - 1‖ < 1) : ‖c‖ = 1 := by
  simpa [h.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := c - 1) (y := 1) (by simpa using h.ne)
theorem norm_map_X_lt_one {e : MvPowerSeries I ℤ_[p] →+* ℂ_[p]} (c : Continuous e) (i : I) : ‖e (X i)‖ < 1 :=
  tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (IsTopologicallyNilpotent.map (φ := e) c (WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (constantCoeff_X i)))
theorem mvPowerSeries_hom_C_of_continuous {ev : MvPowerSeries I ℤ_[p] →+* MvPowerSeries J ℂ_[p]} (c : Continuous ev) (a : ℤ_[p]) : ev (C a) = C (zC p a) :=
  congrFun (PadicInt.denseRange_intCast.equalizer (g := ev ∘ C) (h := C ∘ zC p) (c.comp WithPiTopology.continuous_C)
    (WithPiTopology.continuous_C.comp ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val)) (funext fun n => by simp)) a
variable [Finite I]
theorem exists_substitution_norm_coeff_le_one (a : I → MvPowerSeries J ℂ_[p]) (h : ∀ i d, ‖coeff d (a i)‖ ≤ 1) (h0 : ∀ i, ‖constantCoeff (a i)‖ < 1) :
    ∃ ev : MvPowerSeries I ℤ_[p] →+* MvPowerSeries J ℂ_[p], Continuous ev ∧ (∀ i, ev (X i) = a i) ∧ ∀ f d, ‖coeff d (ev f)‖ ≤ 1 := by
  let S : Subring ℂ_[p] :=
    { carrier := Metric.closedBall 0 1
      mul_mem' := fun u v => mem_closedBall_zero_iff.2 ((norm_mul_le _ _).trans (mul_le_one₀ (mem_closedBall_zero_iff.1 u) (norm_nonneg _) (mem_closedBall_zero_iff.1 v)))
      one_mem' := by simp
      add_mem' := fun u v => mem_closedBall_zero_iff.2 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (mem_closedBall_zero_iff.1 u) (mem_closedBall_zero_iff.1 v)))
      zero_mem' := by simp
      neg_mem' := fun u => by simpa using u }
  have : CompleteSpace S := (Metric.isClosed_closedBall (x := (0 : ℂ_[p])) (ε := 1)).completeSpace_coe
  have := isLinearTopology_of_norm_le_one (S := S) fun x => mem_closedBall_zero_iff.1 x.2
  let ι : ℤ_[p] →+* S := (zC p).codRestrict S fun z => mem_closedBall_zero_iff.2 ((norm_algebraMap' ℂ_[p] z.1).trans_le z.2)
  have cι : Continuous ((C (σ := J)).comp ι) := WithPiTopology.continuous_C.comp (((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).subtype_mk _)
  let b i : MvPowerSeries J S := fun d => ⟨coeff d (a i), mem_closedBall_zero_iff.2 (h i d)⟩
  have hb : HasEval b := ⟨fun i => LinearTopology.isTopologicallyNilpotent_of_constantCoeff (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := constantCoeff (b i)) (h0 i)), by simp [Filter.cofinite_eq_bot]⟩
  refine ⟨(map S.subtype).comp (eval₂Hom cι hb), Continuous.comp (g := map S.subtype) (continuous_pi fun t => continuous_subtype_val.comp (continuous_apply t)) (coe_eval₂Hom cι hb ▸ continuous_eval₂ cι hb),
    fun i => ?_, fun f d => mem_closedBall_zero_iff.1 (coeff d (eval₂Hom cι hb f)).2⟩
  rw [RingHom.comp_apply, coe_eval₂Hom, eval₂_X]
  rfl
theorem exists_translation_to_variable_or_point (c : I → ℂ_[p]) (hc : ∀ i, ‖c i - 1‖ < 1) (σ : I → Option J) :
    ∃ ev : MvPowerSeries I ℤ_[p] →+* MvPowerSeries J ℂ_[p], Continuous ev ∧ ∀ i, ev (1 + X i) = C (c i) * (1 + (σ i).elim 0 X) := by
  classical
  obtain ⟨ev, k, e, -⟩ := exists_substitution_norm_coeff_le_one (fun i => C (c i - 1) + C (c i) * (σ i).elim 0 X) (fun i d => by
    rw [map_add, coeff_C_mul, coeff_C]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by split_ifs <;> simp [(hc i).le]) ?_)
    cases σ i
    · simp
    · rw [norm_mul, norm_eq_one_of_norm_sub_one_lt_one (hc i), Option.elim_some, coeff_X]
      split_ifs <;> simp) fun i => by cases σ i <;> simpa using hc i
  exact ⟨ev, k, fun i => by rw [map_add, e, map_one, map_sub, map_one]; ring⟩
theorem injective_translation {c : I → ℂ_[p]} (hc : ∀ i, ‖c i - 1‖ < 1) {ev : MvPowerSeries I ℤ_[p] →+* MvPowerSeries I ℂ_[p]} (k : Continuous ev) (e : ∀ i, ev (1 + X i) = C (c i) * (1 + X i)) : Function.Injective ev :=
  (injective_iff_map_eq_zero ev).2 fun f o => ext fun d => by
    have c0 : ∀ i, c i ≠ 0 := fun i => norm_ne_zero_iff.1 (by simp [norm_eq_one_of_norm_sub_one_lt_one (hc i)])
    have := seriesVanishingAtTorsionPoints_holds p _ Unit (fun _ => f) (fun _ => 1) (fun w s _ => by
      obtain ⟨F, m⟩ := eval_factors_through_expansion_at_point (fun i => w (1 + X i) / c i) fun i => by
        rw [div_sub_one (c0 i), norm_div, norm_eq_one_of_norm_sub_one_lt_one (hc i), div_one, show w (1 + X i) - c i = w (X i) + -(c i - 1) by simp; ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (norm_map_X_lt_one s i) (by rw [norm_neg]; exact hc i))
      replace m := m c ev w hc k s e fun i => (mul_div_cancel₀ _ (c0 i)).symm
      rw [Fintype.sum_unique, one_mul, m, o, ← map_zero ev, ← m, map_zero]) d
    rw [Fintype.sum_unique, one_mul] at this
    exact Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective (this.trans (map_zero _).symm))
theorem exists_injective_translation (c : I → ℂ_[p]) (hc : ∀ i, ‖c i - 1‖ < 1) :
    ∃ ev : MvPowerSeries I ℤ_[p] →+* MvPowerSeries I ℂ_[p], Continuous ev ∧ Function.Injective ev ∧ ∀ i, ev (1 + X i) = C (c i) * (1 + X i) :=
  (exists_translation_to_variable_or_point c hc some).imp fun _ k => ⟨k.1, injective_translation hc k.1 k.2, k.2⟩
theorem exists_eval_translate_block_point_block (c c' : I → ℂ_[p]) (hc : ∀ i, ‖c i - 1‖ < 1) (hc' : ∀ i, ‖c' i - 1‖ < 1) : ∃ ev : MvPowerSeries (I × Bool) ℤ_[p] →+* MvPowerSeries I ℂ_[p], Continuous ev ∧
    ∀ i, ev (1 + X (i, true)) = C (c i) * (1 + X i) ∧ ev (1 + X (i, false)) = C (c' i) :=
  (exists_translation_to_variable_or_point (fun z : I × Bool => cond z.2 (c z.1) (c' z.1)) (by rintro ⟨i, _ | _⟩ <;> simp [hc, hc']) fun z => cond z.2 (some z.1) none).imp fun _ k =>
    ⟨k.1, fun i => ⟨k.2 _, by simpa using k.2 (i, false)⟩⟩
end ProPGrothendieck.IR
