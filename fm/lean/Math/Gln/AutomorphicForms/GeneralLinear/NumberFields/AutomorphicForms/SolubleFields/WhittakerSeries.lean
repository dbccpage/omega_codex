import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ConverseSteps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology
noncomputable section
namespace GeneralLinearForms.OneLevel.Gluing
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Main.Top
open GeneralLinearForms.ArchimedeanConverse (DD ub IsRightFixedAtFinitePlaces IsZeroModOn)
open GeneralLinearForms.Proofs₂.WhittakerSeriesGluing (uw_eq_tsum ub_eq_tsum fam_tr cong_mono cong_col norm_cv_neg)
open GeneralLinearForms.Proofs₂.LongWeylElement (invTranspose_mul₁₁ invTranspose_invTranspose₉ invTranspose_blockEmbed)
open GeneralLinearForms.Proofs₂.DualWhittakerFunction (localComponent_invTranspose localComponent_longWeylElement archComponent_invTranspose archComponent_longWeylElement)
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed)

variable {k : Type} [Field k] [NumberField k] {m : ℕ} {S : Finset (Pl k)} {W : G k (m + 1) → ℂ} {a b : G k m → ℂ}

theorem major [AdeleTopologyProperties k] (ha : IsWhittakerTypeWeight S 1 a) (hF : Fam S 1 W) (g : G k (m + 1)) (hg : IsDominatedByGauge S fun x => W (x * g)) :
    ∃ u : RationalUnipotentCosets k m → ℝ, Summable u ∧ ∀ γ : RationalUnipotentCosets k m, ∀ o ∈ (BoundedEntriesSet₂ 2 : Set (G k (m + 1))), ‖W (uh (rat γ.out) * (o * g)) * a (rat γ.out)‖ ≤ u γ := by
  obtain ⟨ca, hU⟩ := converseParameterLists_gw_holds k m S 1 1 _ a hg (fam_tr hF g) ha
  have cu : Continuous (uh : G k m → G k (m + 1)) := (reduction_theory_aux_five k (m + 1) m).2.1 _
  obtain ⟨C, e, h⟩ := unipotentCosetSumMajorant_holds k m _ 2 hU fun o =>
    ⟨((hg.1.comp (continuous_mul_const o)).comp cu).mul ca, (s_converseTheoremPreliminaries_St_fam k S 1).2 m _ a (fam_tr (fam_tr hF g) o) ha⟩
  have hs := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h 1)
  simp only [map_one, mul_one, rs, mul_assoc] at hs
  refine ⟨_, ENNReal.summable_toReal hs, fun γ o ho => ?_⟩
  have hle := le_iSup₂ (f := fun o (_ : o ∈ (BoundedEntriesSet₂ 2 : Set (G k (m + 1)))) => ‖W (uh (rat γ.out) * (o * g)) * a (rat γ.out)‖ₑ) o ho
  simpa only [toReal_enorm] using ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hs γ) hle

theorem summable_whittaker_series₂ [AdeleTopologyProperties k] (ha : IsWhittakerTypeWeight S 1 a) (hF : Fam S 1 W) (g : G k (m + 1)) (hg : IsDominatedByGauge S fun x => W (x * g)) :
    Summable fun γ : RationalUnipotentCosets k m => W (uh (rat γ.out) * g) * a (rat γ.out) := by
  obtain ⟨u, hu, h⟩ := major ha hF g hg
  refine Summable.of_norm_bounded hu fun γ => ?_
  simpa only [one_mul] using h γ 1 (mem_of_mem_nhds (s_converseTheoremPreliminaries_St_base.om k (m + 1)).nhd)

theorem cont [AdeleTopologyProperties k] (ha : IsWhittakerTypeWeight S 1 a) (hF : Fam S 1 W) (hg : ∀ g, IsDominatedByGauge S fun x => W (x * g)) : Continuous (uw a W) := by
  have cW : Continuous W := by simpa only [mul_one] using (hg 1).1
  refine continuous_iff_continuousAt.2 fun g => ?_
  obtain ⟨u, hu, h⟩ := major ha hF g (hg g)
  have c1 : ContinuousOn (fun o => uw a W (o * g)) (BoundedEntriesSet₂ 2) := by
    simp only [uw_eq_tsum]
    exact continuousOn_tsum (fun γ => ((cW.comp ((continuous_const_mul _).comp (continuous_mul_const g))).mul continuous_const).continuousOn) hu h
  have c2 := (c1.continuousAt (s_converseTheoremPreliminaries_St_base.om k (m + 1)).nhd).comp_of_eq
    (continuous_mul_const g⁻¹).continuousAt (mul_inv_cancel g)
  simpa only [Function.comp_def, inv_mul_cancel_right] using c2

theorem hk [AdeleTopologyProperties k] (ha : IsWhittakerTypeWeight S 1 a) (hF : Fam S 1 W) (hg : ∀ g, IsDominatedByGauge S fun x => W (x * g))
    {v : Pl k} {t : GL (Fin (m + 1)) (v.adicCompletion k)} (hf : (MulAction.orbit (KO v (m + 1)) (t : _ ⧸ KO v (m + 1))).Finite)
    {l : ℂ} (hl : ∀ X, hecke v t W X = l * W X) (g : G k (m + 1)) : hecke v t (uw a W) g = l * uw a W g := by
  unfold hecke
  rw [finsum_mem_eq_finite_toFinset_sum _ hf]
  simp only [uw_eq_tsum]
  rw [← Summable.tsum_finsetSum (fun h _ => summable_whittaker_series₂ ha hF _ (hg _)), ← tsum_mul_left]
  refine tsum_congr fun γ => ?_
  have := hl (uh (rat γ.out) * g)
  unfold hecke at this
  rw [finsum_mem_eq_finite_toFinset_sum _ hf] at this
  simp only [mul_assoc] at this
  rw [← Finset.sum_mul, this, mul_assoc]

theorem fxA (h : IsRightFixedAtFinitePlaces S W) : IsRightFixedAtFinitePlaces S (uw a W) := fun κ g h0 h1 => by simp only [uw_eq_tsum, ← mul_assoc, h κ _ h0 h1]
theorem fxB (h : IsRightFixedAtFinitePlaces S W) : IsRightFixedAtFinitePlaces S (ub b W) := fun κ g h0 h1 => by simp only [ub_eq_tsum, ← mul_assoc, h κ _ h0 h1]

theorem cen (z : (Ad k)ˣ) (h : ∃ c : ℂ, ∀ g, W (blockScalarDiagonal (m + 1) z * g) = c * W g) : ∃ c : ℂ, ∀ g, uw a W (blockScalarDiagonal (m + 1) z * g) = c * uw a W g := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun g => ?_⟩
  simp only [uw_eq_tsum]
  rw [← tsum_mul_left]
  refine tsum_congr fun γ => ?_
  rw [← mul_assoc, ← GeneralLinearForms.GodementJacquet.CosetSumTermBound.scalarUnit_mul_comm₂, mul_assoc, hc, mul_assoc]

theorem exists_whittakerSeries_mirabolic_invariant (ha : IsWhittakerTypeWeight S 1 a) (hF : Fam S 1 W) : ∃ M, IsModulus₂ S M ∧ ∀ p, IsUnipotentFromRow m p → Cong S M (rat p) → ∀ g, uw a W (rat p * g) = uw a W g := by
  obtain ⟨M, hM, h⟩ := s_converseTheoremPreliminaries_St_invP k m S 1 a ha
  refine ⟨M, hM, fun p hq hc g => ?_⟩
  simpa only [uw, mul_assoc] using h _ p (fam_tr hF g) hq hc

theorem exists_dualSeries_row_invariant (hb : IsWhittakerTypeWeight S (-1) b) (hF : Fam S 1 W) : ∃ M, IsModulus₂ S M ∧ ∀ r : Fin m → k, IsZeroModOn S M r → ∀ g, ub b W (rat (row r) * g) = ub b W g := by
  obtain ⟨M, hM, h⟩ := s_converseTheoremPreliminaries_St_invP k m S (-1) b hb
  have hwl := converseParameterLists_wl_holds
  refine ⟨M, hM, fun r hr g => ?_⟩
  have hr' : IsZeroModOn S M (-r) := fun v hv a => by rw [Pi.neg_apply, norm_cv_neg]; exact hr v hv a
  have := h (du fun x => W (x * g)) (RankinSelbergDefinitions.col m (-r)) ((s_converseTheoremPreliminaries_St_fam k S 1).1 _ _ (fam_tr hF _))
    (s_ArchimedeanConverse_St_blk k m 1 r (-r)).2.2.2.2.1
    (cong_col (s_converseTheoremPreliminaries_St_base.bas k) (s_converseTheoremPreliminaries_St_base.cmp k _) hM.2.1 hr')
  unfold ub
  rw [← this]
  congr 2
  funext x
  have e2 : transposeInverse₃ (rat (RankinSelbergDefinitions.col m (-r) : GL (Fin (m + 1)) k)) = rat (row r) := ((hwl k (m + 1)).2.2.2.2.2 (Ad k) (algebraMap k (Ad k))).2 _ |>.symm
  simp only [du]
  rw [((hwl (Ad k) (m + 1)).1 _ _).1, e2]
  simp only [mul_assoc]

theorem agree (ha : IsWhittakerTypeWeight S 1 a) (hb : IsWhittakerTypeWeight S (-1) b) (hF : Fam S 1 W) (H : DD W a b = 0) (h : G k m) : uw a W (uh h) = ub b W (uh h) := by
  have hW := converseParameterLists_wl_holds
  have C := s_converseTheoremPreliminaries_St_base.cmp k m
  obtain ⟨z, c0, i1⟩ := C.ex (glInfiniteComponent h) (fun v => if v ∈ S then 1 else gv v h) (by
    filter_upwards [C.ae h] with v h1
    split_ifs
    exacts [one_mem _, h1])
  have c1 : ∀ v ∉ S, gv v z = gv v h := fun v hv => by rw [i1, if_neg hv]
  have c2 : ∀ v ∈ S, gv v z = gv v 1 := fun v hv => by rw [i1, if_pos hv, map_one]
  have t1 : transposeInverse₃ (1 : G k m) = 1 := by
    have := invTranspose_mul₁₁ (1 : G k m) 1
    rw [mul_one] at this
    exact left_eq_mul.1 this
  have A : uw a W (uh h) = sumOverUnipotentCosets (rs W a) z := by
    rw [uw_eq_tsum]
    refine tsum_congr fun γ => ?_
    unfold rs
    rw [map_mul, hF.1 (uh (rat γ.out) * uh h) (uh (rat γ.out) * uh z) (by simp only [map_mul, archComponent_adelicBlockEmbed, c0])
      (fun v hv => by simp only [map_mul, localComponent_adelicBlockEmbed₂, c1 v hv]), ha.dep (rat γ.out * z) (rat γ.out) fun v hv => by rw [map_mul, c2 v hv, map_one, mul_one]]
  have B : ub b W (uh h) = sumOverUnipotentCosets (rs (du W) b) (transposeInverse₃ z) := by
    rw [ub_eq_tsum]
    refine tsum_congr fun γ => ?_
    unfold rs du
    rw [hF.1 (wl (m + 1) * transposeInverse₃ (uh (rat γ.out)) * uh h) (wl (m + 1) * transposeInverse₃ (up m.le_succ (rat γ.out * transposeInverse₃ z)))
      (by simp only [map_mul, invTranspose_mul₁₁, invTranspose_blockEmbed, invTranspose_invTranspose₉, archComponent_adelicBlockEmbed, archComponent_invTranspose hW, archComponent_longWeylElement hW, c0, mul_assoc])
      (fun v hv => by simp only [map_mul, invTranspose_mul₁₁, invTranspose_blockEmbed, invTranspose_invTranspose₉, localComponent_adelicBlockEmbed₂, localComponent_invTranspose hW, localComponent_longWeylElement hW, c1 v hv, mul_assoc]),
      hb.dep (rat γ.out * transposeInverse₃ z) (rat γ.out * transposeInverse₃ 1) (fun v hv => by simp only [map_mul, localComponent_invTranspose hW, c2 v hv]), t1, mul_one]
  rw [A, B, ← sub_eq_zero]
  exact congrFun H z

end GeneralLinearForms.OneLevel.Gluing
