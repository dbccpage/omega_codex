import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerSupport.InnerIntegral
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.WhittakerSupport
variable {x : LF}

theorem q_gt_one (x : LF) : (1 : ℝ) < x.q := by
  have h0 := ArtinGaloisProofs.z6int2.q_pos x
  have h1 : x.q ≠ 1 := fun h => x.v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  exact_mod_cast (show 1 < x.q by omega)

theorem norm_unif' (D : Ms x) : ‖D.ϖ.val‖ = ((x.q : ℝ))⁻¹ := by
  have hϖ := D.unif
  unfold RamanujanSelberg.Unif at hϖ
  rw [NumberField.FinitePlace.norm_def, hϖ, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  have e : ∀ h, Multiplicative.toAdd (WithZero.unzero (x := WithZero.exp (-1 : ℤ)) h) = -1 := fun h => rfl
  rw [e]; simp [LF.q]

theorem norm_k1 (k : RamanujanSelberg.KO x.v 1) : ‖k.1.val 0 0‖ = 1 := by
  have := ArtinGaloisProofs.GodementJacquetBox.norm_det_integralGL_one k
  rw [GeneralLinearGroup.val_det_apply, Matrix.det_unique] at this
  exact this

theorem norm_uniformizer_zpow_mul_unit (D : Ms x) (a : ℤ) (k : RamanujanSelberg.KO x.v 1) :
    ‖(D.ϖ ^ a).val * k.1.val 0 0‖ = (x.q : ℝ) ^ (-(a : ℝ)) := by
  have hq : (0 : ℝ) < x.q := by have := q_gt_one x; linarith
  rw [norm_mul, norm_k1, mul_one, Units.val_zpow_eq_zpow_val, norm_zpow, norm_unif', _root_.inv_zpow',
    ← Real.rpow_intCast, Int.cast_neg]

theorem exists_norm_fc_le (D : Ms x) {f : x.K → ℂ} (h1 : IsLocallyConstant f) (h2 : HasCompactSupport f) :
    ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ y, ‖fc D f y‖ ≤ Cf := by
  refine ⟨∫ t, ‖f t‖ ∂D.dx, integral_nonneg fun _ => norm_nonneg _, fun y => ?_⟩
  unfold fc
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext t
  rw [norm_mul, Circle.norm_coe, mul_one]

theorem haar_units_univ_lt_top (D : Ms x) : D.dk 1 Set.univ < ∞ := by
  have := D.haarK 1
  have hc : CompactSpace (RamanujanSelberg.KO x.v 1) := isCompact_iff_compactSpace.1 ArtinGaloisProofs.GodementJacquetBox.isCompact_integralGL_one
  exact isCompact_univ.measure_lt_top

theorem summable_pow_natAbs (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : Summable fun a : ℤ => r ^ a.natAbs := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa using summable_geometric_of_lt_one h0 h1
  · simpa using summable_geometric_of_lt_one h0 h1

def truncatedNormPower (T β : ℝ) (θ : x.K) : ℝ := if θ ≠ 0 ∧ ‖θ‖ ≤ T then ‖θ‖ ^ (β - 1) else 0

theorem b_bound (q T β : ℝ) (hq : 1 < q) (hβ : 0 < β) (a : ℤ) :
    (if q ^ (-(a : ℝ)) ≤ T then (q ^ (-(a : ℝ))) ^ β else 0) ≤ max 1 (T ^ (2 * β)) * (q ^ (-β)) ^ a.natAbs := by
  have hq0 : 0 ≤ q := by linarith
  have hqp : 0 < q := by linarith
  split_ifs with h
  · have e2 : (q ^ (-β)) ^ a.natAbs = q ^ (-β * |(a : ℝ)|) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0, Nat.cast_natAbs, Int.cast_abs]
    rw [e2]
    rcases le_or_gt 0 a with ha | ha
    · have : |(a : ℝ)| = a := abs_of_nonneg (by exact_mod_cast ha)
      rw [this, ← Real.rpow_mul hq0, show -(a : ℝ) * β = -β * a by ring]
      exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
    · have : |(a : ℝ)| = -a := abs_of_neg (by exact_mod_cast ha)
      rw [this]
      have e1 : (q ^ (-(a : ℝ))) ^ β = (q ^ (-(a : ℝ))) ^ (2 * β) * q ^ (-β * -(a : ℝ)) := by
        rw [← Real.rpow_mul hq0, ← Real.rpow_mul hq0, ← Real.rpow_add hqp]; ring_nf
      rw [e1]
      refine mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow (by positivity) h (by positivity)).trans (le_max_right _ _))
        (by positivity)
  · positivity

theorem measurable_truncatedNormPower (T β : ℝ) : Measurable (truncatedNormPower (x := x) T β) := by
  unfold truncatedNormPower
  refine Measurable.ite ?_ (measurable_norm.pow_const _) measurable_const
  exact (measurableSet_singleton (0 : x.K)).compl.inter (measurableSet_le measurable_norm measurable_const)

theorem pow_integrable (D : Ms x)
    (hM1 : ∀ g : x.K → ℝ≥0∞, Measurable g → ∫⁻ θ, g θ * ‖θ‖ₑ⁻¹ ∂D.dx =
      ENNReal.ofReal (vU D / (D.dk 1 Set.univ).toReal) * ∑' a : ℤ, ∫⁻ k, g ((D.ϖ ^ a).val * k.1.val 0 0) ∂D.dk 1)
    (β : ℝ) (hβ : 0 < β) (T : ℝ) : Integrable (truncatedNormPower T β) D.dx := by
  have hq := q_gt_one x
  refine ⟨(measurable_truncatedNormPower T β).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  let g : x.K → ℝ≥0∞ := fun θ => ENNReal.ofReal (if θ ≠ 0 ∧ ‖θ‖ ≤ T then ‖θ‖ ^ β else 0)
  have hg : Measurable g := by
    refine ENNReal.measurable_ofReal.comp (Measurable.ite ?_ (measurable_norm.pow_const _) measurable_const)
    exact (measurableSet_singleton (0 : x.K)).compl.inter (measurableSet_le measurable_norm measurable_const)
  have eq : ∀ θ, ‖truncatedNormPower T β θ‖ₑ = g θ * ‖θ‖ₑ⁻¹ := by
    intro θ
    by_cases hc : θ ≠ 0 ∧ ‖θ‖ ≤ T
    · have hp : 0 < ‖θ‖ := norm_pos_iff.2 hc.1
      simp only [truncatedNormPower, g, if_pos hc]
      rw [Real.enorm_eq_ofReal (by positivity), Real.rpow_sub_one hp.ne', ENNReal.ofReal_div_of_pos hp,
        ofReal_norm_eq_enorm, div_eq_mul_inv]
    · simp [truncatedNormPower, g, hc]
  rw [lintegral_congr eq, hM1 g hg]
  have hk : ∀ a : ℤ, ∫⁻ k, g ((D.ϖ ^ a).val * k.1.val 0 0) ∂D.dk 1 =
      ENNReal.ofReal (if (x.q : ℝ) ^ (-(a : ℝ)) ≤ T then ((x.q : ℝ) ^ (-(a : ℝ))) ^ β else 0) * D.dk 1 Set.univ := by
    intro a
    rw [← lintegral_const]
    refine lintegral_congr fun k => ?_
    simp only [g]
    rw [norm_uniformizer_zpow_mul_unit]
    have hne : (D.ϖ ^ a).val * k.1.val 0 0 ≠ 0 := by
      rw [← norm_pos_iff, norm_uniformizer_zpow_mul_unit]; exact Real.rpow_pos_of_pos (by linarith) _
    by_cases hT : (x.q : ℝ) ^ (-(a : ℝ)) ≤ T
    · rw [if_pos ⟨hne, hT⟩, if_pos hT]
    · rw [if_neg (fun h => hT h.2), if_neg hT]
  simp_rw [hk]
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ?_ (haar_units_univ_lt_top D))
  have hs := (summable_pow_natAbs ((x.q : ℝ) ^ (-β)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith))).mul_left (max 1 (T ^ (2 * β)))
  calc ∑' a : ℤ, ENNReal.ofReal (if (x.q : ℝ) ^ (-(a : ℝ)) ≤ T then ((x.q : ℝ) ^ (-(a : ℝ))) ^ β else 0)
      ≤ ∑' a : ℤ, ENNReal.ofReal (max 1 (T ^ (2 * β)) * ((x.q : ℝ) ^ (-β)) ^ a.natAbs) :=
        ENNReal.tsum_le_tsum fun a => ENNReal.ofReal_le_ofReal (b_bound _ T β hq hβ a)
    _ = ENNReal.ofReal (∑' a : ℤ, max 1 (T ^ (2 * β)) * ((x.q : ℝ) ^ (-β)) ^ a.natAbs) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun a => by positivity) hs).symm
    _ < ∞ := ENNReal.ofReal_lt_top

theorem whittaker_integrand_integrable {k m : ℕ} (D : Ms x) (W : x.G (k + 2) → ℂ) (f : x.K → ℂ) (hf1 : IsLocallyConstant f)
    (hf2 : HasCompactSupport f) (hinv : ∀ g j : x.G (k + 2), InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g)
    (hM1 : ∀ g : x.K → ℝ≥0∞, Measurable g → ∫⁻ θ, g θ * ‖θ‖ₑ⁻¹ ∂D.dx =
      ENNReal.ofReal (vU D / (D.dk 1 Set.univ).toReal) * ∑' a : ℤ, ∫⁻ k, g ((D.ϖ ^ a).val * k.1.val 0 0) ∂D.dk 1)
    (Rf : ℝ) (hRf : ∀ y, Rf < ‖y‖ → fc D f y = 0) (T R C : ℝ) (M : ℕ)
    (hb : ∀ (θ : x.K) (ρ : Fin (k + 2 - 1) → x.K), θ ≠ 0 → ‖r0 ρ‖ ≤ Rf → ev W (CompanionTorusMatrix θ ρ) ≠ 0 →
      ‖θ‖ ≤ T ∧ (∀ i, ‖ρ i‖ ≤ R) ∧ ‖ev W (CompanionTorusMatrix θ ρ)‖ ≤ C * ‖θ‖ ^ (-(M : ℤ)))
    (s : ℂ) (hs : (((k + 2 : ℕ) : ℝ) - 1) / 2 + M < s.re) :
    Integrable (itg D W f s) (D.dx.prod (Measure.pi fun _ => D.dx)) := by
  have := D.haar
  have hn : 2 ≤ k + 2 := by omega
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_fc_le D hf1 hf2
  set β : ℝ := s.re - (((k + 2 : ℕ) : ℝ) - 1) / 2 - M with hβdef
  have hβ : 0 < β := by rw [hβdef]; linarith
  set R' := max R 0
  let ψ : (Fin (k + 2 - 1) → x.K) → ℝ := (Metric.closedBall (0 : Fin (k + 2 - 1) → x.K) R').indicator fun _ => 1
  have hψ : Integrable ψ (Measure.pi fun _ => D.dx) := by
    refine IntegrableOn.integrable_indicator ?_ Metric.isClosed_closedBall.measurableSet
    exact integrableOn_const (isCompact_closedBall (0 : Fin (k + 2 - 1) → x.K) R').measure_lt_top.ne
  have hbd : Integrable (fun z : x.K × (Fin (k + 2 - 1) → x.K) => (max C 0 * Cf) * (truncatedNormPower T β z.1 * ψ z.2))
      (D.dx.prod (Measure.pi fun _ => D.dx)) :=
    ((pow_integrable D hM1 β hβ T).mul_prod hψ).const_mul _
  have hmeas : Measurable (itg D W f s) := by
    unfold itg
    have h1 := ev_meas hn W hinv
    have h2 : Measurable fun z : x.K × (Fin (k + 2 - 1) → x.K) => fc D f (r0 z.2) := by
      have e : (fun z : x.K × (Fin (k + 2 - 1) → x.K) => fc D f (r0 z.2)) = fun z => fc D f (z.2 ⟨0, by omega⟩) := by
        funext z; rw [r0_eq hn]
      rw [e]
      exact ((ArtinGaloisProofs.ElementaryZetaIntegral.continuous_fch D hf1 hf2).comp ((continuous_apply (⟨0, by omega⟩ : Fin (k + 2 - 1))).comp
        (continuous_snd (X := x.K) (Y := Fin (k + 2 - 1) → x.K)))).measurable
    have h3 : Measurable fun z : x.K × (Fin (k + 2 - 1) → x.K) =>
        ((‖z.1‖ : ℝ) : ℂ) ^ (s - (((k + 2 : ℕ) : ℂ) - 1) / 2 - 1) :=
      (Complex.measurable_ofReal.comp (measurable_norm.comp measurable_fst)).pow_const _
    exact (h1.mul h2).mul h3
  refine hbd.mono' hmeas.aestronglyMeasurable (.of_forall fun z => ?_)
  obtain ⟨θ, ρ⟩ := z
  have hφ0 : 0 ≤ truncatedNormPower T β θ := by unfold truncatedNormPower; split_ifs <;> positivity
  have hψ0 : 0 ≤ ψ ρ := by simp only [ψ]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  unfold itg
  by_cases h0 : ev W (CompanionTorusMatrix θ ρ) * fc D f (r0 ρ) = 0
  · rw [h0, zero_mul, norm_zero]; positivity
  have hev : ev W (CompanionTorusMatrix θ ρ) ≠ 0 := left_ne_zero_of_mul h0
  have hfc : fc D f (r0 ρ) ≠ 0 := right_ne_zero_of_mul h0
  have hθ : θ ≠ 0 := fun h => hev (by rw [h, ev_Gm_zero hn])
  have hr0 : ‖r0 ρ‖ ≤ Rf := by
    by_contra hc; exact hfc (hRf _ (lt_of_not_ge hc))
  obtain ⟨hT, hR, hC⟩ := hb θ ρ hθ hr0 hev
  have ht : 0 < ‖θ‖ := norm_pos_iff.2 hθ
  have hφ : truncatedNormPower T β θ = ‖θ‖ ^ (β - 1) := by simp only [truncatedNormPower]; rw [if_pos ⟨hθ, hT⟩]
  have hψ1 : ψ ρ = 1 := by
    simp only [ψ]
    rw [Set.indicator_of_mem]
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => (hR i).trans (le_max_left _ _)
  rw [hφ, hψ1, mul_one, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
  have hre : (s - (((k + 2 : ℕ) : ℂ) - 1) / 2 - 1).re = s.re - (((k + 2 : ℕ) : ℝ) - 1) / 2 - 1 := by simp
  rw [hre]
  have hz : ‖θ‖ ^ (-(M : ℤ)) = ‖θ‖ ^ (-(M : ℝ)) := by rw [← Real.rpow_intCast]; simp
  have hCθ : ‖ev W (CompanionTorusMatrix θ ρ)‖ ≤ max C 0 * ‖θ‖ ^ (-(M : ℝ)) := by
    rw [← hz]; exact hC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  calc ‖ev W (CompanionTorusMatrix θ ρ)‖ * ‖fc D f (r0 ρ)‖ * ‖θ‖ ^ (s.re - (((k + 2 : ℕ) : ℝ) - 1) / 2 - 1)
      ≤ max C 0 * ‖θ‖ ^ (-(M : ℝ)) * Cf * ‖θ‖ ^ (s.re - (((k + 2 : ℕ) : ℝ) - 1) / 2 - 1) := by
        gcongr
        exact hCf _
    _ = max C 0 * Cf * ‖θ‖ ^ (β - 1) := by
        rw [hβdef, mul_right_comm (max C 0), mul_assoc (max C 0 * Cf), ← Real.rpow_add ht]
        ring_nf

end ArtinGaloisProofs.WhittakerSupport
