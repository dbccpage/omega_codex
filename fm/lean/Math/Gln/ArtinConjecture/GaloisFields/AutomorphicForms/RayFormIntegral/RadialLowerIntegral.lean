import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormIntegral.EdgeVectors
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.AdelicDeterminant
import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.Jacobian
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter
open scoped Classical ContDiff ComplexOrder Topology ENNReal
noncomputable section
namespace ArtinGaloisProofs.RayFormEdgeVectors
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGalois.RayForm ArtinGaloisProofs.SlabStokes
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma sc_sc {r s : ℝ} (z : X.Z) : sc X r (sc X s z) = sc X (r * s) z := by
  simp [sc, smul_smul]

lemma sc_one (z : X.Z) : sc X 1 z = z := by simp [sc]

lemma mv_sc (g : GL (Fin N) K) (r : ℝ) (z : X.Z) : ArtinGaloisProofs.StabilizerFiniteness.mv X g (sc X r z) = sc X r (ArtinGaloisProofs.StabilizerFiniteness.mv X g z) := by
  simp [ArtinGaloisProofs.StabilizerFiniteness.mv, sc, act_smul]

lemma measurable_scaling : Measurable fun p : X.Z × ℝ => sc X p.2 p.1 := by
  have h1 : Measurable fun q : X.H × ℝ => q.2 • q.1 := (continuous_snd.smul continuous_fst).measurable
  exact (h1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    (measurable_snd.comp measurable_fst)

lemma sum_slab_indicator {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) (w : X.Z) (hw : w.1 ∈ X.cone) :
    ∑' g : GL (Fin N) K, (X.slab D).indicator (fun _ => (1 : ℝ≥0∞)) (ArtinGaloisProofs.StabilizerFiniteness.mv X g w) =
      (Set.Icc (1 : ℝ) (Real.exp 1)).indicator (fun _ => (1 : ℝ≥0∞)) (X.m w) := by
  obtain ⟨g0, hg0, hu⟩ := hD.2.2 w hw
  rw [tsum_eq_single g0 fun g hg => Set.indicator_of_notMem (fun h => hg (hu g h.1)) _]
  have hm : X.m (ArtinGaloisProofs.StabilizerFiniteness.mv X g0 w) = X.m w := det_modulus_invariant K N X g0 w hw
  by_cases h : X.m w ∈ Set.Icc (1 : ℝ) (Real.exp 1)
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem]
    exact ⟨hg0, by rw [hm]; exact h.1, by rw [hm]; exact h.2⟩
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem]
    exact fun h' => h ⟨hm ▸ h'.2.1, hm ▸ h'.2.2⟩

lemma lintegral_inv_mul_indicator_Icc {k : ℕ} (hk : 0 < k) {m : ℝ} (hm : 0 < m) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r⁻¹ *
      (Set.Icc (1 : ℝ) (Real.exp 1)).indicator (fun _ => (1 : ℝ≥0∞)) (r⁻¹ ^ k * m) = ENNReal.ofReal (k : ℝ)⁻¹ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set a : ℝ := (m / Real.exp 1) ^ (k : ℝ)⁻¹ with ha
  set b : ℝ := m ^ (k : ℝ)⁻¹ with hb
  have ha0 : 0 < a := Real.rpow_pos_of_pos (div_pos hm (Real.exp_pos 1)) _
  have hb0 : 0 < b := Real.rpow_pos_of_pos hm _
  have hab : a ≤ b := Real.rpow_le_rpow (div_pos hm (Real.exp_pos 1)).le
    (div_le_self hm.le (by have := Real.add_one_le_exp (1 : ℝ); linarith)) (by positivity)
  have hset : ∀ r : ℝ, 0 < r → ((r⁻¹ ^ k * m ∈ Set.Icc (1 : ℝ) (Real.exp 1)) ↔ r ∈ Set.Icc a b) := by
    intro r hr
    have hrk : 0 < r ^ k := pow_pos hr k
    have e1 : r⁻¹ ^ k * m = m / r ^ k := by rw [inv_pow]; field_simp
    rw [e1, Set.mem_Icc, Set.mem_Icc, le_div_iff₀ hrk, one_mul, div_le_iff₀ hrk]
    have e2 : ∀ x : ℝ, 0 ≤ x → (x ≤ r ^ k ↔ x ^ (k : ℝ)⁻¹ ≤ r) := fun x hx => by
      rw [Real.rpow_inv_le_iff_of_pos hx hr.le hk', Real.rpow_natCast]
    have e3 : (r ^ k ≤ m ↔ r ≤ b) := by
      rw [hb, Real.le_rpow_inv_iff_of_pos hr.le hm.le hk', Real.rpow_natCast]
    rw [e3, and_comm, ← e2 _ (div_pos hm (Real.exp_pos 1)).le, div_le_iff₀ (Real.exp_pos 1), mul_comm]
  calc ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r⁻¹ *
        (Set.Icc (1 : ℝ) (Real.exp 1)).indicator (fun _ => (1 : ℝ≥0∞)) (r⁻¹ ^ k * m)
      = ∫⁻ r in Set.Ioi (0 : ℝ), (Set.Icc a b).indicator (fun r => ENNReal.ofReal r⁻¹) r := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        by_cases h : r ∈ Set.Icc a b
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hset r hr).2 h), mul_one]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ((hset r hr).1 h')), mul_zero]
    _ = ∫⁻ r in Set.Icc a b, ENNReal.ofReal r⁻¹ := by
        rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
          Set.inter_eq_left.2 (show Set.Icc a b ⊆ Set.Ioi 0 from fun r hr => lt_of_lt_of_le ha0 hr.1)]
    _ = ENNReal.ofReal (∫ r in Set.Icc a b, r⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · exact (continuousOn_inv₀.mono fun r hr => (lt_of_lt_of_le ha0 hr.1).ne').integrableOn_compact isCompact_Icc
        · exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr =>
            inv_nonneg.2 (ha0.le.trans hr.1))
    _ = ENNReal.ofReal (k : ℝ)⁻¹ := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha0 hb0]
        congr 1
        rw [ha, hb, ← Real.div_rpow hm.le (div_pos hm (Real.exp_pos 1)).le, div_div_cancel₀ hm.ne',
          Real.log_rpow (Real.exp_pos 1), Real.log_exp, mul_one]

def RadialSlabIntegral (D : Set X.Z) (w : X.Z) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r⁻¹ * (X.slab D).indicator (fun _ => (1 : ℝ≥0∞)) (sc X r⁻¹ w)

lemma Tw_meas {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) : Measurable (RadialSlabIntegral X D) := by
  have := ArtinGaloisProofs.StabilizerFiniteness.countable_ga_quotient X
  have hIm : Measurable ((X.slab D).indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator (measurableSet_slab₆ X hD.1)
  have : Measurable fun p : X.Z × ℝ => ENNReal.ofReal p.2⁻¹ * (X.slab D).indicator (fun _ => (1 : ℝ≥0∞)) (sc X p.2⁻¹ p.1) :=
    (measurable_snd.inv.ennreal_ofReal).mul (hIm.comp ((measurable_scaling X).comp (measurable_fst.prodMk measurable_snd.inv)))
  exact this.lintegral_prod_right'

lemma Tw_zero {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) (w : X.Z) (hw : w.1 ∉ X.cone) : RadialSlabIntegral X D w = 0 := by
  rw [RadialSlabIntegral, setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) fun r hr => ?_, lintegral_zero]
  have hr0 : (0 : ℝ) < r := hr
  have : (X.slab D).indicator (fun _ => (1 : ℝ≥0∞)) (sc X r⁻¹ w) = 0 := by
    rw [Set.indicator_of_notMem]
    intro h
    exact hw ((cone_smul_iff X (inv_pos.2 hr0)).1 (hD.2.1 _ h.1))
  show ENNReal.ofReal r⁻¹ * (X.slab D).indicator (fun _ => (1 : ℝ≥0∞)) (sc X r⁻¹ w) = 0
  rw [this, mul_zero]

lemma Tw_sum {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) (z : X.Z) (hz : z ∈ D) :
    ∑' g : GL (Fin N) K, RadialSlabIntegral X D (ArtinGaloisProofs.StabilizerFiniteness.mv X g z) = ENNReal.ofReal ((N * Fintype.card X.Φ : ℕ) : ℝ)⁻¹ := by
  have := ArtinGaloisProofs.StabilizerFiniteness.countable_ga_quotient X
  have hzc := hD.2.1 z hz
  have hIm : Measurable ((X.slab D).indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator (measurableSet_slab₆ X hD.1)
  have hmeas : ∀ g : GL (Fin N) K, Measurable fun r : ℝ =>
      ENNReal.ofReal r⁻¹ * (X.slab D).indicator (fun _ => (1 : ℝ≥0∞)) (sc X r⁻¹ (ArtinGaloisProofs.StabilizerFiniteness.mv X g z)) :=
    fun g => (measurable_id.inv.ennreal_ofReal).mul
      (hIm.comp ((measurable_scaling X).comp (measurable_const.prodMk measurable_id.inv)))
  simp only [RadialSlabIntegral]
  rw [← lintegral_tsum fun g => (hmeas g).aemeasurable]
  rw [← lintegral_inv_mul_indicator_Icc (card_pos X) (m_pos X hzc)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (0 : ℝ) < r := hr
  rw [ENNReal.tsum_mul_left]
  have e : ∑' g : GL (Fin N) K, (X.slab D).indicator (fun _ => (1 : ℝ≥0∞)) (sc X r⁻¹ (ArtinGaloisProofs.StabilizerFiniteness.mv X g z)) =
      (Set.Icc (1 : ℝ) (Real.exp 1)).indicator (fun _ => (1 : ℝ≥0∞)) (r⁻¹ ^ (N * Fintype.card X.Φ) * X.m z) := by
    have hb := sum_slab_indicator X hD (sc X r⁻¹ z) (cone_smul X (inv_pos.2 hr0) hzc)
    rw [m_sc] at hb
    simp_rw [← mv_sc]
    exact hb
  rw [e]

theorem lintegral_slab_radial_eq {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) (F : X.Z → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z in X.slab D, (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (X.q' + X.q)) * F (sc X r z)) ∂X.μ =
      ∫⁻ w, F w * RadialSlabIntegral X D w ∂X.μ := by
  have := ArtinGaloisProofs.StabilizerFiniteness.countable_ga_quotient X
  have hsf : SFinite X.μ := by unfold Setup.μ; infer_instance
  have hsm := measurableSet_slab₆ X hD.1
  set I : X.Z → ℝ≥0∞ := (X.slab D).indicator fun _ => 1 with hI
  have hIm : Measurable I := measurable_const.indicator hsm
  have hrw : Measurable fun p : ℝ × X.Z => sc X p.1⁻¹ p.2 :=
    (measurable_scaling X).comp (measurable_snd.prodMk measurable_fst.inv)
  rw [lintegral_lintegral_swap ((((measurable_snd.pow_const _).ennreal_ofReal).mul
    (hF.comp (measurable_scaling X))).aemeasurable)]
  have hin : ∀ r ∈ Set.Ioi (0 : ℝ), ∫⁻ z in X.slab D, ENNReal.ofReal (r ^ (X.q' + X.q)) * F (sc X r z) ∂X.μ =
      ∫⁻ w, ENNReal.ofReal r⁻¹ * (I (sc X r⁻¹ w) * F w) ∂X.μ := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    rw [lintegral_const_mul (f := fun z => F (sc X r z)) _ (hF.comp (sc_meas X r)),
      lintegral_const_mul (f := fun w => I (sc X r⁻¹ w) * F w) _ ((hIm.comp (sc_meas X r⁻¹)).mul hF)]
    have h1 : ∫⁻ z in X.slab D, F (sc X r z) ∂X.μ = ∫⁻ z, I (sc X r⁻¹ (sc X r z)) * F (sc X r z) ∂X.μ := by
      rw [← lintegral_indicator hsm]
      refine lintegral_congr fun z => ?_
      rw [sc_sc, inv_mul_cancel₀ hr0.ne', sc_one]
      by_cases hz : z ∈ X.slab D <;> simp [hI, hz]
    have h2 : ∫⁻ z, I (sc X r⁻¹ (sc X r z)) * F (sc X r z) ∂X.μ =
        ENNReal.ofReal ((r ^ (1 + X.q' + X.q))⁻¹) * ∫⁻ w, I (sc X r⁻¹ w) * F w ∂X.μ := by
      have h := lintegral_map_equiv (μ := X.μ) (fun w => I (sc X r⁻¹ w) * F w) (scE X hr0.ne')
      rw [scalingEquiv_coe, map_sc X hr0, lintegral_smul_measure] at h
      rw [← h]; rfl
    rw [h1, h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have : r ^ (1 + X.q' + X.q) = r * r ^ (X.q' + X.q) := by rw [add_assoc, pow_add, pow_one]
    rw [this]; field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioi hin]
  rw [lintegral_lintegral_swap (((measurable_fst.inv.ennreal_ofReal).mul
    ((hIm.comp hrw).mul (hF.comp measurable_snd))).aemeasurable)]
  refine lintegral_congr fun w => ?_
  have e : ∀ r : ℝ, ENNReal.ofReal r⁻¹ * (I (sc X r⁻¹ w) * F w) = F w * (ENNReal.ofReal r⁻¹ * I (sc X r⁻¹ w)) :=
    fun r => by ring
  simp_rw [e]
  exact lintegral_const_mul (f := fun r : ℝ => ENNReal.ofReal r⁻¹ * I (sc X r⁻¹ w)) _
    ((measurable_id.inv.ennreal_ofReal).mul (hIm.comp ((measurable_scaling X).comp (measurable_const.prodMk measurable_id.inv))))

theorem lintegral_mul_radialSlabIntegral (hL : QuotientUnfoldingLintegral) {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) (F : X.Z → ℝ≥0∞) (hF : Measurable F)
    (hinv : ∀ g z, z.1 ∈ X.cone → F z = ArtinGaloisProofs.ThetaIntegralHolomorphy.NormDetJacobianFactor g * F (ArtinGaloisProofs.StabilizerFiniteness.mv X g z)) :
    ∫⁻ w, F w * RadialSlabIntegral X D w ∂X.μ = ENNReal.ofReal ((N * Fintype.card X.Φ : ℕ) : ℝ)⁻¹ * ∫⁻ z in D, F z ∂X.μ := by
  have := ArtinGaloisProofs.StabilizerFiniteness.countable_ga_quotient X
  have hsf : SFinite X.μ := by unfold Setup.μ; infer_instance
  rw [← setLIntegral_eq_of_support_subset (s := {w : X.Z | w.1 ∈ X.cone}) (fun w hw => by
    by_contra hc
    exact hw (by simp [Tw_zero X hD w hc])), ArtinGaloisProofs.ThetaIntegralHolomorphy.quo' X hL hD (fun w => F w * RadialSlabIntegral X D w) (hF.mul (Tw_meas X hD))]
  rw [setLIntegral_congr_fun hD.1 (g := fun z => F z * ENNReal.ofReal ((N * Fintype.card X.Φ : ℕ) : ℝ)⁻¹)
    fun z hz => ?_]
  · rw [lintegral_mul_const _ hF, mul_comm]
  · have hzc := hD.2.1 z hz
    calc ∑' g : GL (Fin N) K, ArtinGaloisProofs.ThetaIntegralHolomorphy.NormDetJacobianFactor g * (F (ArtinGaloisProofs.StabilizerFiniteness.mv X g z) * RadialSlabIntegral X D (ArtinGaloisProofs.StabilizerFiniteness.mv X g z))
        = ∑' g : GL (Fin N) K, F z * RadialSlabIntegral X D (ArtinGaloisProofs.StabilizerFiniteness.mv X g z) :=
          tsum_congr fun g => by rw [← mul_assoc, ← hinv g z hzc]
      _ = F z * ∑' g : GL (Fin N) K, RadialSlabIntegral X D (ArtinGaloisProofs.StabilizerFiniteness.mv X g z) := ENNReal.tsum_mul_left
      _ = _ := by rw [Tw_sum X hD z hz]

theorem rad_lint (hL : QuotientUnfoldingLintegral) {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) (F : X.Z → ℝ≥0∞) (hF : Measurable F)
    (hinv : ∀ g z, z.1 ∈ X.cone → F z = ArtinGaloisProofs.ThetaIntegralHolomorphy.NormDetJacobianFactor g * F (ArtinGaloisProofs.StabilizerFiniteness.mv X g z)) :
    ∫⁻ z in X.slab D, (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (X.q' + X.q)) * F (sc X r z)) ∂X.μ =
      ENNReal.ofReal ((N * Fintype.card X.Φ : ℕ) : ℝ)⁻¹ * ∫⁻ z in D, F z ∂X.μ := by
  rw [lintegral_slab_radial_eq X hD F hF, lintegral_mul_radialSlabIntegral X hL hD F hF hinv]

end ArtinGaloisProofs.RayFormEdgeVectors
