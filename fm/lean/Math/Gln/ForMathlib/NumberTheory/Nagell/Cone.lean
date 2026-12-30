import Gln.ForMathlib.Complements
import Gln.ForMathlib.NumberTheory.Nagell.Tent.Defs

open NumberField NumberField.mixedEmbedding NumberField.Units NumberField.Units.dirichletUnitTheorem
  NumberField.InfinitePlace Module

namespace Science.Nagell

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
private theorem repr_logEmbedding (ζ : torsion K) (e : Fin (rank K) → ℤ) (i : Fin (rank K)) :
    ((basisUnitLattice K).ofZLatticeBasis ℝ _).repr
      (logEmbedding K (Additive.ofMul ((ζ : (𝓞 K)ˣ) * ∏ i, fundSystem K i ^ e i))) i = e i := by
  rw [ofMul_mul, map_add, logEmbedding_eq_zero_iff.2 ζ.2, zero_add, ofMul_prod, map_sum]
  simp_rw [ofMul_zpow, map_zsmul, logEmbedding_fundSystem,
    ← Basis.ofZLatticeBasis_apply ℝ _ (basisUnitLattice K), ← Int.cast_smul_eq_zsmul ℝ]
  rw [Basis.repr_sum_self]

open scoped Classical in
private theorem contDiffAt_normAtPlace (w : InfinitePlace K) {x : mixedSpace K} (hx : normAtPlace w x ≠ 0) :
    ContDiffAt ℝ 1 (fun y : mixedSpace K => normAtPlace w y) x := by
  rcases w.isReal_or_isComplex with hw | hw
  · simp_rw [normAtPlace_apply_of_isReal hw] at hx ⊢
    exact ContDiffAt.norm ℝ (f := fun y : mixedSpace K => y.1 ⟨w, hw⟩) (by fun_prop) (norm_ne_zero_iff.1 hx)
  · simp_rw [normAtPlace_apply_of_isComplex hw] at hx ⊢
    exact ContDiffAt.norm ℝ (f := fun y : mixedSpace K => y.2 ⟨w, hw⟩) (by fun_prop) (norm_ne_zero_iff.1 hx)

open scoped Classical in
private theorem contDiffAt_mixedNorm {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0) :
    ContDiffAt ℝ 1 (fun y : mixedSpace K => mixedEmbedding.norm y) x := by
  simp_rw [mixedEmbedding.norm_apply]
  exact contDiffAt_prod fun w _ => (contDiffAt_normAtPlace w (mixedEmbedding.norm_ne_zero_iff.1 hx w)).pow _

open scoped Classical in
private theorem contDiffAt_logMap {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0) :
    ContDiffAt ℝ 1 (fun y : mixedSpace K => logMap y) x := by
  refine contDiffAt_pi.2 fun w => ?_
  simp_rw [logMap_apply]
  have h := mixedEmbedding.norm_ne_zero_iff.1 hx w.1
  exact contDiffAt_const.mul (((contDiffAt_normAtPlace w.1 h).log h).sub
    (((contDiffAt_mixedNorm hx).log hx).mul contDiffAt_const))

open scoped Classical in
private theorem norm_le_of_logMap_le {x : mixedSpace K} {M : ℝ} (h0 : mixedEmbedding.norm x ≠ 0)
    (h1 : mixedEmbedding.norm x ≤ 1) (hM : ‖logMap x‖ ≤ M) :
    ‖x‖ ≤ Real.exp ((Fintype.card {w : InfinitePlace K // w ≠ w₀} + 1) * M) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hne := mixedEmbedding.norm_ne_zero_iff.1 h0
  set l := Real.log (mixedEmbedding.norm x) * (finrank ℚ K : ℝ)⁻¹ with hl
  have hl0 : l ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (mixedEmbedding.norm_nonneg x) h1) (by positivity)
  have hc : ∀ w, |logMap x w| ≤ M := fun w => (norm_le_pi_norm (logMap x) w).trans hM
  have hsum : ∑ w : InfinitePlace K, (mult w : ℝ) * (Real.log (normAtPlace w x) - l) = 0 := by
    have e1 : Real.log (mixedEmbedding.norm x) = ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (normAtPlace w x) := by
      rw [mixedEmbedding.norm_apply, Real.log_prod fun w _ => pow_ne_zero _ (hne w)]
      simp [Real.log_pow]
    have e2 : ∑ w : InfinitePlace K, (mult w : ℝ) = finrank ℚ K := by exact_mod_cast sum_mult_eq
    have e3 : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, e2, ← e1, hl]
    field_simp
    ring
  have key : ∀ w : InfinitePlace K, (mult w : ℝ) * (Real.log (normAtPlace w x) - l) ≤
      (Fintype.card {w : InfinitePlace K // w ≠ w₀} + 1) * M := by
    intro w
    by_cases hw : w = w₀
    · subst hw
      rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hsum
      have : -(Fintype.card {w : InfinitePlace K // w ≠ w₀} * M) ≤
          ∑ w : {w : InfinitePlace K // w ≠ w₀}, (mult w.1 : ℝ) * (Real.log (normAtPlace w.1 x) - l) := by
        have := Finset.card_nsmul_le_sum Finset.univ (fun w => logMap x w) (-M) fun w _ => (abs_le.1 (hc w)).1
        simpa [logMap_apply, hl] using this
      linarith
    · have := (abs_le.1 (hc ⟨w, hw⟩)).2
      rw [logMap_apply] at this
      have h2 : (0 : ℝ) ≤ Fintype.card {w : InfinitePlace K // w ≠ w₀} * M := by positivity
      linarith
  rw [norm_eq_sup'_normAtPlace, Finset.sup'_le_iff]
  intro w _
  rw [← Real.log_le_iff_le_exp (lt_of_le_of_ne (normAtPlace_nonneg _ _) (hne w).symm)]
  have h3 := key w
  have h4 : (1 : ℝ) ≤ mult w := by exact_mod_cast mult_pos
  have h5 : (0 : ℝ) ≤ (Fintype.card {w : InfinitePlace K // w ≠ w₀} + 1) * M := by positivity
  by_contra hc'
  push Not at hc'
  nlinarith

open scoped Classical in
theorem exists_partition (K : Type*) [Field K] [NumberField K] : ∃ ψ : mixedSpace K → ℝ,
    (∀ (c : ℝ) (x : mixedSpace K), c ≠ 0 → mixedEmbedding.norm x ≠ 0 → ψ (c • x) = ψ x) ∧
    (∀ x : mixedSpace K, mixedEmbedding.norm x ≠ 0 → HasSum (fun u : (𝓞 K)ˣ => ψ (u • x)) 1) ∧
    ∀ W : ℝ → ℝ, ContDiff ℝ 1 W → (∀ u, u ≤ 1 / 2 ∨ 1 ≤ u → W u = 0) →
      ∃ (A : NNReal) (R : ℝ), LipschitzWith A (fun x : mixedSpace K => W (mixedEmbedding.norm x) * ψ x) ∧
        ∀ x : mixedSpace K, R < ‖x‖ → W (mixedEmbedding.norm x) * ψ x = 0 := by
  let B := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  let _ : Fintype (torsion K) := Fintype.ofFinite _
  have hT : (Fintype.card (torsion K) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun x => (∏ i, tent (B.repr (logMap x) i)) / Fintype.card (torsion K), ?_, ?_, ?_⟩
  · intro c x hc hx
    simp only [logMap_real_smul hx hc]
  · intro x hx
    have hb : Function.Bijective fun a : torsion K × (Fin (rank K) → ℤ) =>
        (a.1 : (𝓞 K)ˣ) * ∏ i, fundSystem K i ^ a.2 i := by
      rw [Function.bijective_iff_existsUnique]
      intro u
      simpa only [eq_comm] using exist_unique_eq_mul_prod K u
    rw [← (Equiv.ofBijective _ hb).hasSum_iff]
    have := (hasSum_prod_tent (T := torsion K) fun i => B.repr (logMap x) i).div_const (Fintype.card (torsion K))
    rw [div_self hT] at this
    refine (congrArg (HasSum · (1 : ℝ)) (funext fun a => ?_)).mp this
    simp only [Function.comp_apply, Equiv.ofBijective_apply, logMap_unit_smul _ hx, map_add, Finsupp.add_apply, B,
      repr_logEmbedding]
  · intro W hW h0
    have hR : ∀ x : mixedSpace K,
        Real.exp ((Fintype.card {w : InfinitePlace K // w ≠ w₀} + 1) * ∑ i, ‖B i‖) < ‖x‖ →
        W (mixedEmbedding.norm x) * ((∏ i, tent (B.repr (logMap x) i)) / Fintype.card (torsion K)) = 0 := by
      intro x hx
      by_contra hne
      have h1 := left_ne_zero_of_mul hne
      have h2 := Finset.prod_ne_zero_iff.1 (div_ne_zero_iff.1 (right_ne_zero_of_mul hne)).1
      have h3 : ¬ (mixedEmbedding.norm x ≤ 1 / 2 ∨ 1 ≤ mixedEmbedding.norm x) := fun h => h1 (h0 _ h)
      push Not at h3
      refine absurd (norm_le_of_logMap_le (by linarith [h3.1]) h3.2.le ?_) (not_le.2 hx)
      rw [← B.sum_repr (logMap x)]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have h4 : ¬ (B.repr (logMap x) i ≤ -1 ∨ 1 ≤ B.repr (logMap x) i) := fun h => h2 i hi (tent_eq_zero h)
      push Not at h4
      rw [_root_.norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨h4.1.le, h4.2.le⟩)
    have hC : ContDiff ℝ 1 fun x : mixedSpace K =>
        W (mixedEmbedding.norm x) * ((∏ i, tent (B.repr (logMap x) i)) / Fintype.card (torsion K)) := by
      refine contDiff_iff_contDiffAt.2 fun x => ?_
      by_cases hx : mixedEmbedding.norm x = 0
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        have : ∀ᶠ y in nhds x, mixedEmbedding.norm y < 1 / 2 :=
          (mixedEmbedding.continuous_norm K).continuousAt.eventually_lt continuousAt_const (by rw [hx]; norm_num)
        filter_upwards [this] with y hy
        rw [h0 _ (Or.inl hy.le), zero_mul]
      · refine (hW.contDiffAt.comp x (contDiffAt_mixedNorm hx)).mul (ContDiffAt.div_const ?_ _)
        refine contDiffAt_prod fun i _ => (ContourModels.Lines.contDiff_tent 1).contDiffAt.comp x ?_
        exact (LinearMap.toContinuousLinearMap (B.coord i)).contDiff.contDiffAt.comp x (contDiffAt_logMap hx)
    obtain ⟨A, hA⟩ := hC.lipschitzWith_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall 0 _) fun x hx => hR x (by simpa using hx)) one_ne_zero
    exact ⟨A, _, hA, hR⟩

end Science.Nagell
