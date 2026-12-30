import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CohomologyStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.ExponentialLogarithm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.DualNumbers

noncomputable section
namespace ProPGrothendieck.IR
open MvPowerSeries Filter Topology ProPGrothendieck.PadicSimpsonCocycles
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {I : Type}
theorem isLinearTopology_of_norm_le_one {S : Type} [NormedCommRing S] [IsUltrametricDist S] (h : ∀ x : S, ‖x‖ ≤ 1) : IsLinearTopology S S := by
  let B : {ε : ℝ // 0 < ε} → Ideal S := fun ε => ⟨(IsUltrametricDist.ball_openAddSubgroup S ε.2).toAddSubgroup.toAddSubmonoid, fun r x m =>
    mem_ball_zero_iff.2 (((norm_mul_le r x).trans (mul_le_of_le_one_left (norm_nonneg _) (h r))).trans_lt (mem_ball_zero_iff.1 m))⟩
  exact .mk_of_hasBasis S (p := fun _ => True) (s := B) (Metric.nhds_basis_ball.to_hasBasis (fun ε e => ⟨⟨ε, e⟩, trivial, le_rfl⟩) fun ε _ => ⟨ε.1, ε.2, le_rfl⟩)
theorem exists_continuous_eval_X_eq [Finite I] {B : Type} [NormedCommRing B] [IsUltrametricDist B] [CompleteSpace B] (φ : ℤ_[p] →+* B) (c : Continuous φ) (h : ∀ z, ‖φ z‖ ≤ 1) (a : I → B) (ha : ∀ i, ‖a i‖ < 1) :
    ∃ ev : MvPowerSeries I ℤ_[p] →+* B, Continuous ev ∧ ∀ i, ev (X i) = a i := by
  let S : Subring B :=
    { carrier := Metric.closedBall 0 1
      mul_mem' := fun u v => mem_closedBall_zero_iff.2 ((norm_mul_le _ _).trans (mul_le_one₀ (mem_closedBall_zero_iff.1 u) (norm_nonneg _) (mem_closedBall_zero_iff.1 v)))
      one_mem' := by simpa using h 1
      add_mem' := fun u v => mem_closedBall_zero_iff.2 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (mem_closedBall_zero_iff.1 u) (mem_closedBall_zero_iff.1 v)))
      zero_mem' := by simp
      neg_mem' := fun u => by simpa using u }
  have : CompleteSpace S := (Metric.isClosed_closedBall (x := (0 : B)) (ε := 1)).completeSpace_coe
  have := isLinearTopology_of_norm_le_one (S := S) fun x => mem_closedBall_zero_iff.1 x.2
  have cφ : Continuous (φ.codRestrict S fun z => mem_closedBall_zero_iff.2 (h z)) := c.subtype_mk _
  have he : HasEval fun i => (⟨a i, mem_closedBall_zero_iff.2 (ha i).le⟩ : S) := ⟨fun i => tendsto_pow_atTop_nhds_zero_of_norm_lt_one (ha i), by simp [cofinite_eq_bot]⟩
  refine ⟨S.subtype.comp (eval₂Hom cφ he), continuous_subtype_val.comp (coe_eval₂Hom cφ he ▸ continuous_eval₂ cφ he), fun i => ?_⟩
  rw [RingHom.comp_apply, coe_eval₂Hom, eval₂_X]
  rfl
theorem exists_continuous_eval_dualNumber [Finite I] (a : I → DualNumber ℂ_[p]) (ha : ∀ i, ‖(a i).fst‖ < 1) : ∃ ev : MvPowerSeries I ℤ_[p] →+* DualNumber ℂ_[p], Continuous ev ∧ ∀ i, ev (X i) = a i := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun i => ‖(a i).snd‖).bddAbove
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm ℂ_[p] (max C 0)
  have t0 : 0 < ‖t‖ := (le_max_right _ _).trans_lt ht
  let ι : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])
  have cι : Continuous ι := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
  obtain ⟨ev, c, e⟩ := exists_continuous_eval_X_eq (B := hmD p) ((TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]).comp ι) (cι.prodMk continuous_const)
    (fun z => max_le ((norm_algebraMap' ℂ_[p] z.1).trans_le z.2) (norm_zero.trans_le zero_le_one)) (fun i => ((a i).fst, (a i).snd / t))
    fun i => max_lt (ha i) (by
      rw [norm_div, div_lt_one t0]
      exact ((hC ⟨i, rfl⟩).trans (le_max_left _ _)).trans_lt ht)
  refine ⟨(TrivSqZeroExt.map (t • LinearMap.id : ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p])).toRingHom.comp ev, Continuous.comp (g := TrivSqZeroExt.map _) ?_ c, fun i => ?_⟩
  · exact Continuous.congr (f := fun z : DualNumber ℂ_[p] => (z.fst, t * z.snd)) (TrivSqZeroExt.continuous_fst.prodMk (continuous_const.mul TrivSqZeroExt.continuous_snd))
      fun z => TrivSqZeroExt.ext (TrivSqZeroExt.fst_map _ _).symm (TrivSqZeroExt.snd_map (t • LinearMap.id : ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p]) z).symm
  · exact (congrArg (TrivSqZeroExt.map _) (e i)).trans (TrivSqZeroExt.ext (TrivSqZeroExt.fst_map _ _) ((TrivSqZeroExt.snd_map _ _).trans (mul_div_cancel₀ _ (norm_pos_iff.1 t0))))
theorem exists_continuous_eval_mvPowerSeries [Finite I] {J : Type} (a : I → MvPowerSeries J ℤ_[p]) (ha : ∀ i, constantCoeff (a i) = 0) :
    ∃ ev : MvPowerSeries I ℤ_[p] →+* MvPowerSeries J ℤ_[p], Continuous ev ∧ ∀ i, ev (X i) = a i := by
  have := isLinearTopology_of_norm_le_one (S := ℤ_[p]) PadicInt.norm_le_one
  have he : HasEval a := ⟨fun i => WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (ha i), by simp [cofinite_eq_bot]⟩
  have c : Continuous (C : ℤ_[p] →+* MvPowerSeries J ℤ_[p]) := WithPiTopology.continuous_C
  exact ⟨eval₂Hom c he, coe_eval₂Hom c he ▸ continuous_eval₂ c he, fun i => by rw [coe_eval₂Hom, eval₂_X]⟩
theorem continuous_eval_mvPowerSeries_ext {R : Type} [CommRing R] [TopologicalSpace R] [T2Space R] {e e' : MvPowerSeries I ℤ_[p] →+* R} (c : Continuous e) (c' : Continuous e') (h : ∀ i, e (X i) = e' (X i)) : e = e' := by
  have k : Continuous (C : ℤ_[p] →+* MvPowerSeries I ℤ_[p]) := WithPiTopology.continuous_C
  have a : e ∘ C = e' ∘ C := PadicInt.denseRange_intCast.equalizer (c.comp k) (c'.comp k) (funext fun n => by simp)
  have b : e.comp MvPolynomial.coeToMvPowerSeries.ringHom = e'.comp MvPolynomial.coeToMvPowerSeries.ringHom :=
    MvPolynomial.ringHom_ext (fun r => by simpa using congrFun a r) fun i => by simpa using h i
  exact DFunLike.coe_injective (WithPiTopology.denseRange_toMvPowerSeries.equalizer c c' (funext (DFunLike.congr_fun b)))
end ProPGrothendieck.IR
