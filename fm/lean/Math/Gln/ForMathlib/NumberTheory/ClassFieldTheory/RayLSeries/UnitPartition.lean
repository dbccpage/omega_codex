import Gln.ForMathlib.Analysis.HomogeneousLatticeSum
import Gln.ForMathlib.Analysis.TentFunction
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.RayGroups
import Gln.ForMathlib.NumberTheory.NumberField.InfinitePlaces

noncomputable section
namespace ClassFieldTheory
open NumberField NumberField.InfinitePlace Filter NumberField.Units.dirichletUnitTheorem Topology
open NumberField.Units AnalyticNumberTheory AlgebraicNumberTheory
open scoped Classical Pointwise

variable {K : Type} [Field K] [NumberField K]

def RealCoordsPos (x : mixedEmbedding.mixedSpace K) : Prop := ∀ w, 0 < x.1 w

omit [NumberField K] in
theorem realCoordsPos_mixedEmbedding_iff (a : K) : RealCoordsPos (mixedEmbedding K a) ↔ IsTotallyPositive a := by
  refine ⟨fun h φ => ?_, fun h w => h (embedding_of_isReal w.2)⟩
  obtain ⟨w, hw, rfl⟩ := exists_embedding_of_isReal_eq φ
  exact h ⟨w, hw⟩

omit [NumberField K] in
theorem mixedEmbedding_units_pow_fst_pos (v : (𝓞 K)ˣ) {m : ℕ} (hm : Even m) (w : {w : InfinitePlace K // IsReal w}) :
    0 < (mixedEmbedding K (((v ^ m : (𝓞 K)ˣ) : 𝓞 K) : K)).1 w := by
  rw [mixedEmbedding.mixedEmbedding_apply_isReal, Units.val_pow_eq_pow_val,
    RingOfIntegers.coe_eq_algebraMap, map_pow, map_pow]
  exact hm.pow_pos (by simp)

theorem exists_mul_norm_le_normAtPlace (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : mixedEmbedding.mixedSpace K, mixedEmbedding.norm x ≠ 0 →
      ‖mixedEmbedding.logMap x‖ ≤ M → ∀ w, δ * ‖x‖ ≤ mixedEmbedding.normAtPlace w x := by
  refine ⟨Real.exp (-(2 * (Fintype.card (InfinitePlace K) * M))), Real.exp_pos _,
    fun x hx hM w => ?_⟩
  set n : ℝ := (Module.finrank ℚ K : ℝ)
  set a : InfinitePlace K → ℝ := fun w => (mult w : ℝ) *
    (Real.log (mixedEmbedding.normAtPlace w x) - Real.log (mixedEmbedding.norm x) * n⁻¹) with ha
  have hpos : ∀ w, 0 < mixedEmbedding.normAtPlace w x := fun w =>
    lt_of_le_of_ne (mixedEmbedding.normAtPlace_nonneg w x)
      (mixedEmbedding.norm_ne_zero_iff.mp hx w).symm
  have hsum : ∑ w, a w = 0 := by
    have hn : (∑ w : InfinitePlace K, (mult w : ℝ)) = n := by
      simp only [n]; rw [← sum_mult_eq (K := K), Nat.cast_sum]
    have hl : ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (mixedEmbedding.normAtPlace w x) =
        Real.log (mixedEmbedding.norm x) := by
      rw [mixedEmbedding.norm_apply, Real.log_prod fun w _ => (pow_pos (hpos w) _).ne']
      simp
    simp only [ha, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hl, hn]
    have : n ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    field_simp
    ring
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hbd : ∀ v, v ≠ w₀ → |a v| ≤ M := by
    intro v hv
    exact (norm_le_pi_norm (mixedEmbedding.logMap x) ⟨v, hv⟩).trans hM
  have hall : ∀ v, |a v| ≤ Fintype.card (InfinitePlace K) * M := by
    intro v
    by_cases hv : v = w₀
    · rw [← Finset.add_sum_erase _ a (Finset.mem_univ v), add_eq_zero_iff_eq_neg] at hsum
      rw [hsum, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ M fun u hu => hbd u ?_).trans ?_
      · rw [← hv]; exact Finset.ne_of_mem_erase hu
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hM0
        exact (Finset.card_le_univ _)
    · exact (hbd v hv).trans (le_mul_of_one_le_left hM0 (Nat.one_le_cast.mpr Fintype.card_pos))
  have hlog : ∀ v, |Real.log (mixedEmbedding.normAtPlace v x) -
      Real.log (mixedEmbedding.norm x) * n⁻¹| ≤ Fintype.card (InfinitePlace K) * M := by
    intro v
    refine le_trans ?_ (hall v)
    rw [ha, abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.mpr mult_pos)
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun v => mixedEmbedding.normAtPlace v x)
  rw [hv, ← Real.exp_log (hpos v), ← Real.exp_log (hpos w), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have := abs_le.mp (hlog v)
  have := abs_le.mp (hlog w)
  linarith

theorem contDiffAt_normAtPlace {x : mixedEmbedding.mixedSpace K} {w : InfinitePlace K}
    (h : mixedEmbedding.normAtPlace w x ≠ 0) :
    ContDiffAt ℝ 1 (mixedEmbedding.normAtPlace w) x := by
  rcases w.isReal_or_isComplex with hw | hw
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hw, norm_ne_zero_iff] at h
    rw [funext (mixedEmbedding.normAtPlace_apply_of_isReal hw)]
    exact ((contDiff_apply ℝ ℝ (⟨w, hw⟩ : {w : InfinitePlace K // IsReal w})).contDiffAt.comp x
      contDiffAt_fst).norm ℝ h
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex hw, norm_ne_zero_iff] at h
    rw [funext (mixedEmbedding.normAtPlace_apply_of_isComplex hw)]
    exact ((contDiff_apply ℝ ℂ (⟨w, hw⟩ : {w : InfinitePlace K // IsComplex w})).contDiffAt.comp x
      contDiffAt_snd).norm ℝ h

theorem contDiffAt_mixedNorm {x : mixedEmbedding.mixedSpace K} (h : mixedEmbedding.norm x ≠ 0) :
    ContDiffAt ℝ 1 mixedEmbedding.norm x := by
  rw [funext fun y : mixedEmbedding.mixedSpace K => mixedEmbedding.norm_apply y]
  exact contDiffAt_prod fun w _ =>
    (contDiffAt_normAtPlace (mixedEmbedding.norm_ne_zero_iff.mp h w)).pow _

theorem contDiffAt_logMap {x : mixedEmbedding.mixedSpace K} (h : mixedEmbedding.norm x ≠ 0) :
    ContDiffAt ℝ 1 mixedEmbedding.logMap x := by
  refine contDiffAt_pi.mpr fun w => ?_
  exact contDiffAt_const.mul
    (((contDiffAt_normAtPlace (mixedEmbedding.norm_ne_zero_iff.mp h w.1)).log
        (mixedEmbedding.norm_ne_zero_iff.mp h w.1)).sub
      (((contDiffAt_mixedNorm h).log h).mul contDiffAt_const))

section
open Module
variable {r : Type} [Fintype r]

def tentWeight (b : Basis r ℝ (logSpace K)) (s : ℝ) (x : mixedEmbedding.mixedSpace K) : ℝ :=
  if RealCoordsPos x ∧ mixedEmbedding.norm x ≠ 0 then
    (∏ i, tent (b.equivFun (mixedEmbedding.logMap x) i)) * mixedEmbedding.norm x ^ (-s)
  else 0

variable (b : Basis r ℝ (logSpace K))

theorem tentWeight_nonneg (s : ℝ) (x : mixedEmbedding.mixedSpace K) : 0 ≤ tentWeight b s x := by
  rw [tentWeight]
  split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun i _ => tent_nonneg _)
      (Real.rpow_nonneg (mixedEmbedding.norm_nonneg _) _)
  · exact le_rfl

theorem continuous_tentWeight (x : mixedEmbedding.mixedSpace K) : Continuous fun s => tentWeight b s x := by
  by_cases h : RealCoordsPos x ∧ mixedEmbedding.norm x ≠ 0
  · simp only [tentWeight, if_pos h]
    exact continuous_const.mul (continuous_const.rpow continuous_neg fun _ => Or.inl h.2)
  · simp only [tentWeight, if_neg h]
    exact continuous_const

theorem tentWeight_smul (s t : ℝ) (x : mixedEmbedding.mixedSpace K) (ht : 0 < t) :
    tentWeight b s (t • x) =
      t ^ (-((finrank ℝ (mixedEmbedding.mixedSpace K) : ℝ) * s)) * tentWeight b s x := by
  have hP : RealCoordsPos (t • x) ↔ RealCoordsPos x := by
    simp only [RealCoordsPos, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left ht]
  have hN : mixedEmbedding.norm (t • x) = t ^ finrank ℚ K * mixedEmbedding.norm x := by
    rw [mixedEmbedding.norm_smul, abs_of_pos ht]
  by_cases h : RealCoordsPos x ∧ mixedEmbedding.norm x ≠ 0
  · rw [tentWeight, tentWeight, if_pos h, if_pos ⟨hP.mpr h.1, hN ▸ mul_ne_zero (pow_ne_zero _ ht.ne') h.2⟩,
      mixedEmbedding.logMap_real_smul h.2 ht.ne', hN,
      Real.mul_rpow (pow_nonneg ht.le _) (mixedEmbedding.norm_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul ht.le, mixedEmbedding.finrank, mul_neg]
    ring
  · rw [tentWeight, tentWeight, if_neg h, if_neg, mul_zero]
    rw [hP, hN, mul_ne_zero_iff]
    exact fun h' => h ⟨h'.1, h'.2.2⟩

theorem exists_lipschitzOnWith_tentWeight_nhds (s₀ : ℝ) {x₀ : mixedEmbedding.mixedSpace K} (hx₀ : x₀ ≠ 0) :
    ∃ C : NNReal, ∃ t ∈ 𝓝 (s₀, x₀),
      LipschitzOnWith C (fun p : ℝ × mixedEmbedding.mixedSpace K => tentWeight b p.1 p.2) t := by
  have hzero : ∀ S : Set (mixedEmbedding.mixedSpace K), S ∈ 𝓝 x₀ → (∀ x ∈ S, ∀ s, tentWeight b s x = 0) →
      ∃ C : NNReal, ∃ t ∈ 𝓝 (s₀, x₀),
        LipschitzOnWith C (fun p : ℝ × mixedEmbedding.mixedSpace K => tentWeight b p.1 p.2) t :=
    fun S hS h => ⟨0, Prod.snd ⁻¹' S, continuous_snd.continuousAt.preimage_mem_nhds hS,
      LipschitzOnWith.of_dist_le_mul fun p hp q hq => by
        simp [h p.2 hp p.1, h q.2 hq q.1]⟩
  by_cases hN : mixedEmbedding.norm x₀ = 0
  · obtain ⟨w, hw⟩ := mixedEmbedding.norm_eq_zero_iff.mp hN
    obtain ⟨δ, hδ, hbd⟩ := exists_mul_norm_le_normAtPlace (K := K) (∑ i, ‖b i‖)
    have hev : ∀ᶠ x in 𝓝 x₀, mixedEmbedding.normAtPlace w x < δ * ‖x‖ := by
      refine (mixedEmbedding.continuous_normAtPlace w).continuousAt.eventually_lt
        (continuous_const.mul continuous_norm).continuousAt ?_
      rw [hw]
      exact mul_pos hδ (norm_pos_iff.mpr hx₀)
    refine hzero _ hev fun x hx s => ?_
    rw [tentWeight]
    split_ifs with h
    · refine mul_eq_zero_of_left ?_ _
      by_contra h0
      rw [← ne_eq, Finset.prod_ne_zero_iff] at h0
      refine (hbd x h.2 ?_ w).not_gt hx
      conv_lhs => rw [← b.sum_equivFun (mixedEmbedding.logMap x)]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_lt_one_of_tent_ne_zero (h0 i hi)).le
    · rfl
  · have hne : ∀ w : {w : InfinitePlace K // IsReal w}, x₀.1 w ≠ 0 := by
      intro w h
      refine mixedEmbedding.norm_ne_zero_iff.mp hN w.1 ?_
      rw [mixedEmbedding.normAtPlace_apply_of_isReal w.2, Subtype.coe_eta, h, norm_zero]
    by_cases hP : RealCoordsPos x₀
    · have hev : ∀ᶠ x in 𝓝 x₀, RealCoordsPos x ∧ mixedEmbedding.norm x ≠ 0 :=
        (eventually_all.mpr fun w : {w : InfinitePlace K // IsReal w} =>
          continuousAt_const.eventually_lt
            ((continuous_apply w).comp continuous_fst).continuousAt (hP w)).and
          ((mixedEmbedding.continuous_norm K).continuousAt.eventually_ne hN)
      have hH : ContDiffAt ℝ 1 (fun p : ℝ × mixedEmbedding.mixedSpace K =>
          (b.equivFun (mixedEmbedding.logMap p.2), mixedEmbedding.norm p.2 ^ (-p.1))) (s₀, x₀) := by
        refine ContDiffAt.prodMk ?_ ?_
        · exact (LinearMap.toContinuousLinearMap b.equivFun.toLinearMap).contDiff.contDiffAt.comp
            (s₀, x₀) ((contDiffAt_logMap hN).comp (s₀, x₀) contDiffAt_snd)
        · exact ((contDiffAt_mixedNorm hN).comp (s₀, x₀) contDiffAt_snd).rpow contDiffAt_fst.neg hN
      have hΦ : LocallyLipschitz (fun q : (r → ℝ) × ℝ => (∏ i, tent (q.1 i)) * q.2) := by
        have h1 : LocallyLipschitz (fun q : (r → ℝ) × ℝ => (fun i => tent (q.1 i), q.2)) := by
          have h2 : LipschitzWith 1 (fun v : r → ℝ => fun i => tent (v i)) := by
            refine LipschitzWith.of_dist_le_mul fun v v' => ?_
            simp only [NNReal.coe_one, one_mul]
            refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
            simpa using (lipschitzWith_tent.dist_le_mul (v i) (v' i)).trans
              (by simpa using dist_le_pi_dist v v' i)
          exact ((h2.comp LipschitzWith.prod_fst).prodMk LipschitzWith.prod_snd).locallyLipschitz
        have h3 : ContDiff ℝ 1 (fun q : (r → ℝ) × ℝ => (∏ i, q.1 i) * q.2) :=
          (contDiff_prod fun i _ => (contDiff_apply ℝ ℝ i).comp contDiff_fst).mul contDiff_snd
        exact h3.locallyLipschitz.comp h1
      obtain ⟨C₁, t₁, ht₁, hL₁⟩ := hH.exists_lipschitzOnWith
      obtain ⟨C₂, t₂, ht₂, hL₂⟩ := hΦ (b.equivFun (mixedEmbedding.logMap x₀),
        mixedEmbedding.norm x₀ ^ (-s₀))
      refine ⟨C₂ * C₁, (t₁ ∩ _ ⁻¹' t₂) ∩ Prod.snd ⁻¹' {x | RealCoordsPos x ∧ mixedEmbedding.norm x ≠ 0},
        inter_mem (inter_mem ht₁ (hH.continuousAt.preimage_mem_nhds ht₂))
          (continuous_snd.continuousAt.preimage_mem_nhds hev), ?_⟩
      refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
      simp only [tentWeight, if_pos (show RealCoordsPos p.2 ∧ mixedEmbedding.norm p.2 ≠ 0 from hp.2),
        if_pos (show RealCoordsPos q.2 ∧ mixedEmbedding.norm q.2 ≠ 0 from hq.2)]
      refine (hL₂.dist_le_mul _ hp.1.2 _ hq.1.2).trans ?_
      rw [NNReal.coe_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hL₁.dist_le_mul p hp.1.1 q hq.1.1) C₂.coe_nonneg
    · obtain ⟨w, hw⟩ := not_forall.mp hP
      have hlt : x₀.1 w < 0 := lt_of_le_of_ne (not_lt.mp hw) (hne w)
      have hev : ∀ᶠ x in 𝓝 x₀, x.1 w < 0 :=
        ((continuous_apply w).comp continuous_fst).continuousAt.eventually_lt
          continuousAt_const hlt
      refine hzero _ hev fun x hx s => if_neg fun h => ?_
      exact absurd (h.1 w) (not_lt.mpr (le_of_lt hx))

theorem exists_lipschitzOnWith_tentWeight : ∃ C : NNReal, ∀ s ∈ Set.Icc (1 : ℝ) 2,
    LipschitzOnWith C (tentWeight b s) {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 4} := by
  set S : Set (mixedEmbedding.mixedSpace K) := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 4}
  have hS : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · exact isBounded_iff_forall_norm_le.mpr ⟨4, fun x hx => hx.2⟩
  have hloc : LocallyLipschitzOn (Set.Icc (1 : ℝ) 2 ×ˢ S)
      (fun p : ℝ × mixedEmbedding.mixedSpace K => tentWeight b p.1 p.2) := by
    rintro ⟨s, x⟩ ⟨-, hx⟩
    obtain ⟨C, t, ht, hC⟩ := exists_lipschitzOnWith_tentWeight_nhds b s
      (x₀ := x) (by rintro rfl; simp [S] at hx; linarith)
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
  obtain ⟨C, hC⟩ := hloc.exists_lipschitzOnWith_of_compact (isCompact_Icc.prod hS)
  refine ⟨C, fun s hs => LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  simpa [Prod.dist_eq] using hC.dist_le_mul (s, x) ⟨hs, hx⟩ (s, y) ⟨hs, hy⟩

end

def evenPowUnits (N : ℕ) : Multiplicative (Fin (rank K) → ℤ) →* (𝓞 K)ˣ where
  toFun e := ∏ i, (fundSystem K i ^ (2 * N)) ^ (e.toAdd i)
  map_one' := by simp
  map_mul' e e' := by simp [zpow_add, Finset.prod_mul_distrib]

theorem isMaxRank_fundSystem_pow {N : ℕ} (hN : 0 < N) :
    IsMaxRank fun i => fundSystem K i ^ (2 * N) := by
  have h0 : ((2 * N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : LinearIndependent ℝ fun i => logEmbedding K (Additive.ofMul (fundSystem K i)) :=
    isMaxRank_fundSystem K
  unfold IsMaxRank
  convert h.units_smul fun _ => Units.mk0 _ h0 using 1
  ext1 i
  rw [ofMul_pow, map_nsmul, Pi.smul_apply', Units.smul_mk0, Nat.cast_smul_eq_nsmul]

theorem logEmbedding_evenPowUnits {N : ℕ} (hN : 0 < N) (e : Fin (rank K) → ℤ) :
    logEmbedding K (Additive.ofMul (evenPowUnits N (Multiplicative.ofAdd e))) =
      ∑ i, (e i : ℝ) • basisOfIsMaxRank (isMaxRank_fundSystem_pow (K := K) hN) i := by
  simp only [evenPowUnits, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, ofMul_prod, map_sum, ofMul_zpow,
    map_zsmul, basisOfIsMaxRank_apply, Int.cast_smul_eq_zsmul]

theorem equivFun_logEmbedding_evenPowUnits {N : ℕ} (hN : 0 < N) (e : Fin (rank K) → ℤ) :
    (basisOfIsMaxRank (isMaxRank_fundSystem_pow (K := K) hN)).equivFun
        (logEmbedding K (Additive.ofMul (evenPowUnits N (Multiplicative.ofAdd e)))) =
      fun i => (e i : ℝ) := by
  rw [logEmbedding_evenPowUnits hN, ← Module.Basis.equivFun_symm_apply, LinearEquiv.apply_symm_apply]

theorem evenPowUnits_injective {N : ℕ} (hN : 0 < N) : Function.Injective (evenPowUnits (K := K) N) := by
  intro e e' h
  have h1 := equivFun_logEmbedding_evenPowUnits (K := K) hN e.toAdd
  rw [ofAdd_toAdd, h, ← ofAdd_toAdd e', equivFun_logEmbedding_evenPowUnits hN] at h1
  exact Multiplicative.toAdd.injective (funext fun i => (Int.cast_injective (congrFun h1 i)).symm)

theorem index_range_evenPowUnits_ne_zero {N : ℕ} (hN : 0 < N) : (evenPowUnits (K := K) N).range.index ≠ 0 := by
  have h := isMaxRank_iff_closure_finiteIndex.mp (isMaxRank_fundSystem_pow (K := K) hN)
  have hle : Subgroup.closure (Set.range fun i => fundSystem K i ^ (2 * N)) ≤
      (evenPowUnits (K := K) N).range := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Multiplicative.ofAdd (Pi.single i 1), ?_⟩
    simp [evenPowUnits, Pi.single_apply]
  exact (Subgroup.finiteIndex_of_le hle).index_ne_zero

theorem evenPowUnits_eq_pow (N : ℕ) (e : Multiplicative (Fin (rank K) → ℤ)) :
    evenPowUnits N e = (∏ i, fundSystem K i ^ (e.toAdd i)) ^ (2 * N) := by
  simp only [evenPowUnits, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [← Finset.prod_pow]
  simp only [← zpow_natCast, ← zpow_mul, mul_comm]

theorem hasSum_tentWeight {N : ℕ} (hN : 0 < N) (s : ℝ) {a : K} (ha : a ≠ 0) :
    HasSum (fun u : (evenPowUnits (K := K) N).range =>
        tentWeight (basisOfIsMaxRank (isMaxRank_fundSystem_pow (K := K) hN)) s
          (mixedEmbedding K (((u.1 : 𝓞 K) : K) * a)))
      (if IsTotallyPositive a then |(Algebra.norm ℚ a : ℝ)| ^ (-s) else 0) := by
  set b := basisOfIsMaxRank (isMaxRank_fundSystem_pow (K := K) hN) with hb
  rw [← ((Multiplicative.ofAdd (α := Fin (rank K) → ℤ)).trans
    (MonoidHom.ofInjective (evenPowUnits_injective (K := K) hN)).toEquiv).hasSum_iff]
  set x := mixedEmbedding K a with hx
  have hNx : mixedEmbedding.norm x = |(Algebra.norm ℚ a : ℝ)| := by
    rw [hx, mixedEmbedding.norm_eq_norm, Rat.cast_abs]
  have hx0 : mixedEmbedding.norm x ≠ 0 := by
    rw [hNx]
    simpa using ha
  have hkey : ∀ e : Fin (rank K) → ℤ,
      tentWeight b s (evenPowUnits N (Multiplicative.ofAdd e) • x) =
        (∏ i, tent (e i + b.equivFun (mixedEmbedding.logMap x) i)) *
          (if IsTotallyPositive a then |(Algebra.norm ℚ a : ℝ)| ^ (-s) else 0) := by
    intro e
    set u := evenPowUnits N (Multiplicative.ofAdd e) with hu
    have hP : RealCoordsPos (u • x) ↔ IsTotallyPositive a := by
      rw [← realCoordsPos_mixedEmbedding_iff, ← hx, hu, evenPowUnits_eq_pow, mixedEmbedding.unitSMul_smul]
      refine forall_congr' fun w => ?_
      rw [Prod.fst_mul, Pi.mul_apply, mul_pos_iff_of_pos_left (mixedEmbedding_units_pow_fst_pos _ (even_two_mul N) w)]
    have hNu : mixedEmbedding.norm (u • x) = mixedEmbedding.norm x :=
      mixedEmbedding.norm_unit_smul u x
    rw [tentWeight, hP, hNu, mixedEmbedding.logMap_unit_smul u hx0, map_add, hu, hb,
      equivFun_logEmbedding_evenPowUnits hN, hNx]
    by_cases h : IsTotallyPositive a
    · rw [if_pos ⟨h, hNx ▸ hx0⟩, if_pos h]
      simp
    · rw [if_neg (fun h' => h h'.1), if_neg h, mul_zero]
  have := (hasSum_prod_tent fun i => b.equivFun (mixedEmbedding.logMap x) i).mul_right
    (if IsTotallyPositive a then |(Algebra.norm ℚ a : ℝ)| ^ (-s) else 0)
  rw [one_mul] at this
  refine this.congr_fun fun e => ?_
  rw [← hkey e]
  simp [hx, MonoidHom.ofInjective_apply, map_mul]

theorem exists_unit_partition (N : ℕ) (hN : 0 < N) : ∃ U : Subgroup (𝓞 K)ˣ, U.index ≠ 0 ∧ (∀ u ∈ U, ∃ w : (𝓞 K)ˣ, u = w ^ (2 * N)) ∧
    ∃ F : ℝ → mixedEmbedding.mixedSpace K → ℝ,
      IsHomogeneousFamily (Module.finrank ℝ (mixedEmbedding.mixedSpace K)) F ∧ (∀ s x, 0 ≤ F s x) ∧
      ∀ (s : ℝ) (a : K), a ≠ 0 →
        HasSum (fun u : U => F s (mixedEmbedding K (((u.1 : 𝓞 K) : K) * a)))
          (if IsTotallyPositive a then |(Algebra.norm ℚ a : ℝ)| ^ (-s) else 0) := by
  refine ⟨(evenPowUnits N).range, index_range_evenPowUnits_ne_zero hN, ?_,
    tentWeight (Units.basisOfIsMaxRank (isMaxRank_fundSystem_pow hN)), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨e, rfl⟩
    exact ⟨_, evenPowUnits_eq_pow N e⟩
  · exact fun s t x ht => tentWeight_smul _ s t x ht
  · exact exists_lipschitzOnWith_tentWeight _
  · exact fun x => (continuous_tentWeight _ x).continuousOn
  · exact tentWeight_nonneg _
  · exact fun s a ha => hasSum_tentWeight hN s ha

end ClassFieldTheory
