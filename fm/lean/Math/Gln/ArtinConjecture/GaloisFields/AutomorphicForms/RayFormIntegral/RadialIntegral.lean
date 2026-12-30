import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormIntegral.RadialLowerIntegral
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.ActionDeterminant
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter
open scoped Classical ContDiff ComplexOrder Topology ENNReal
noncomputable section
namespace ArtinGaloisProofs.RayFormEdgeVectors
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGalois.RayForm ArtinGaloisProofs.SlabStokes
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma closedZ (d : Bool) {n : ℕ} : X.Closed d (0 : X.ValuedDifferentialForm n) where
  smooth := fun _ => contDiffOn_const
  eqv := by intros; simp
  lev := by intros; simp
  scale := by intros; simp
  basic := by intros; simp
  closed := by
    intro a x hx
    show extDeriv (fun _ : X.H => (0 : X.H [⋀^Fin n]→L[ℝ] (X.δ → ℂ))) x = 0
    rw [extDeriv, fderiv_const_apply, ContinuousAlternatingMap.alternatizeUncurryFin, map_zero]
  cpt := ⟨∅, ∅, isCompact_empty, Set.empty_subset _, fun _ _ _ h => absurd rfl h⟩

lemma equivariant_zero_form (d : Bool) {n : ℕ} : X.Eqv d (0 : X.ValuedDifferentialForm n) where
  smooth := fun _ => contDiffOn_const
  eqv := by intros; simp
  lev := by intros; simp
  scale := by intros; simp
  basic := by intros; simp

lemma enorm_nn {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ)‖ₑ = ENNReal.ofReal x := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hx]

lemma ofReal_ind (S : Set X.Z) (r : ℝ) (hr : 0 ≤ r) (w : X.Z) :
    ENNReal.ofReal (r * S.indicator (fun _ => (1 : ℝ)) w) = ENNReal.ofReal r * S.indicator (fun _ => (1 : ℝ≥0∞)) w := by
  by_cases h : w ∈ S <;> simp [h]

lemma det_eq (g : GL (Fin N) K) : LinearMap.det (ArtinGaloisProofs.ThetaIntegralHolomorphy.actLinearMap₃ X g) = LinearMap.det (ArtinGaloisProofs.SlabStokes.congruenceActionLinearMap X g) :=
  congrArg LinearMap.det (LinearMap.ext fun _ => rfl)

theorem rad_int (hL : QuotientUnfoldingLintegral) (hQ : Quo) {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) (G : X.Z → ℂ) (hG : Measurable G)
    (hinv : ∀ g z, z.1 ∈ X.cone → G z = ((LinearMap.det (ArtinGaloisProofs.ThetaIntegralHolomorphy.actLinearMap₃ X g) : ℝ) : ℂ) * G (ArtinGaloisProofs.StabilizerFiniteness.mv X g z))
    (hi : IntegrableOn G D X.μ) :
    IntegrableOn (rad X G) (X.slab D) X.μ ∧ ∫ z in D, G z ∂X.μ = kk X * ∫ z in X.slab D, rad X G z ∂X.μ := by
  have := ArtinGaloisProofs.StabilizerFiniteness.countable_ga_quotient X
  have hsf : SFinite X.μ := by unfold Setup.μ; infer_instance
  have hsm := measurableSet_slab₆ X hD.1
  have hc0 : (0 : ℝ) < ((N * Fintype.card X.Φ : ℕ) : ℝ) := by exact_mod_cast card_pos X
  set F : X.Z → ℝ≥0∞ := fun z => ‖G z‖ₑ with hF
  have hFm : Measurable F := hG.enorm
  have hFinv : ∀ g z, z.1 ∈ X.cone → F z = ArtinGaloisProofs.ThetaIntegralHolomorphy.NormDetJacobianFactor g * F (ArtinGaloisProofs.StabilizerFiniteness.mv X g z) := by
    intro g z hz
    simp only [hF]
    rw [hinv g z hz, enorm_mul, ArtinGaloisProofs.ThetaIntegralHolomorphy.Jg_eq_ofReal_abs_det X hL hD g, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
  have hDfin : ∫⁻ z in D, F z ∂X.μ < (⊤ : ℝ≥0∞) := hi.2
  set n := X.q' + X.q with hn
  set f : X.Z × ℝ → ℂ := fun p => ((p.2 ^ n : ℝ) : ℂ) * G (sc X p.2 p.1) with hf
  have hfm : Measurable f :=
    (Complex.measurable_ofReal.comp (measurable_snd.pow_const n)).mul (hG.comp (measurable_scaling X))
  have hfi : Integrable f ((X.μ.restrict (X.slab D)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hfm.enorm.aemeasurable]
    have e : ∫⁻ z, (∫⁻ r, ‖f (z, r)‖ₑ ∂(volume.restrict (Set.Ioi (0 : ℝ)))) ∂(X.μ.restrict (X.slab D)) =
        ∫⁻ z in X.slab D, (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (X.q' + X.q)) * F (sc X r z)) ∂X.μ := by
      refine lintegral_congr fun z => setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr0 : (0 : ℝ) < r := hr
      simp only [hf, hF, enorm_mul]
      rw [enorm_nn (by positivity)]
    rw [e, rad_lint X hL hD F hFm hFinv]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDfin
  refine ⟨hfi.integral_prod_left, ?_⟩
  set IR : X.Z → ℝ := (X.slab D).indicator fun _ => (1 : ℝ) with hIR
  have hIRm : Measurable IR := measurable_const.indicator hsm
  have hP4 : ∀ r ∈ Set.Ioi (0 : ℝ), ∫ z in X.slab D, f (z, r) ∂X.μ =
      ∫ w, (((r⁻¹ * IR (sc X r⁻¹ w)) : ℝ) : ℂ) * G w ∂X.μ := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    simp only [hf]
    rw [integral_const_mul]
    have h1 : ∫ z in X.slab D, G (sc X r z) ∂X.μ = ∫ z, ((IR (sc X r⁻¹ (sc X r z)) : ℝ) : ℂ) * G (sc X r z) ∂X.μ := by
      rw [← integral_indicator hsm]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [sc_sc, inv_mul_cancel₀ hr0.ne', sc_one]
      by_cases hz : z ∈ X.slab D <;> simp [hIR, hz]
    rw [h1, integral_sc X hr0 (fun w => ((IR (sc X r⁻¹ w) : ℝ) : ℂ) * G w), ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have : r ^ (1 + X.q' + X.q) = r * r ^ n := by rw [add_assoc, pow_add, pow_one]
    simp only [this]
    push_cast
    field_simp
  set h : ℝ × X.Z → ℂ := fun p => (((p.1⁻¹ * IR (sc X p.1⁻¹ p.2)) : ℝ) : ℂ) * G p.2 with hh
  have hhm : Measurable h :=
    (Complex.measurable_ofReal.comp (measurable_fst.inv.mul
      (hIRm.comp ((measurable_scaling X).comp (measurable_snd.prodMk measurable_fst.inv))))).mul (hG.comp measurable_snd)
  have hhn : ∀ w, ∫⁻ r, ‖h (r, w)‖ₑ ∂(volume.restrict (Set.Ioi (0 : ℝ))) = F w * RadialSlabIntegral X D w := by
    intro w
    rw [RadialSlabIntegral, ← lintegral_const_mul (f := fun r : ℝ => ENNReal.ofReal r⁻¹ *
      (X.slab D).indicator (fun _ => (1 : ℝ≥0∞)) (sc X r⁻¹ w)) _ ((measurable_id.inv.ennreal_ofReal).mul
      ((measurable_const.indicator hsm).comp ((measurable_scaling X).comp (measurable_const.prodMk measurable_id.inv))))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (0 : ℝ) < r := hr
    simp only [hh, hF, enorm_mul]
    rw [enorm_nn (mul_nonneg (inv_nonneg.2 hr0.le) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)),
      ofReal_ind X _ _ (inv_nonneg.2 hr0.le)]
    ring
  have hhi : Integrable h ((volume.restrict (Set.Ioi (0 : ℝ))).prod X.μ) := by
    refine ⟨hhm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hhm.enorm.aemeasurable]
    simp_rw [hhn]
    rw [lintegral_mul_radialSlabIntegral X hL hD F hFm hFinv]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDfin
  set TR : X.Z → ℝ := fun w => (RadialSlabIntegral X D w).toReal with hTR
  have hTRm : Measurable TR := (Tw_meas X hD).ennreal_toReal
  have hP6 : ∀ w, ∫ r in Set.Ioi (0 : ℝ), h (r, w) = G w * (TR w : ℂ) := by
    intro w
    have hTw : ∫ r in Set.Ioi (0 : ℝ), r⁻¹ * IR (sc X r⁻¹ w) = TR w := by
      rw [integral_eq_lintegral_of_nonneg_ae]
      · rw [hTR]
        dsimp only
        rw [RadialSlabIntegral]
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        exact ofReal_ind X _ _ (inv_nonneg.2 (le_of_lt hr)) _
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact mul_nonneg (inv_nonneg.2 (le_of_lt hr)) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      · exact (measurable_id.inv.mul (hIRm.comp ((measurable_scaling X).comp
          (measurable_const.prodMk measurable_id.inv)))).aestronglyMeasurable
    simp only [hh]
    rw [integral_mul_const, integral_complex_ofReal, hTw, mul_comm]
  have hGT : Integrable (fun w => G w * (TR w : ℂ)) X.μ := by
    refine ⟨(hG.mul (Complex.measurable_ofReal.comp hTRm)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ w, ‖G w * (TR w : ℂ)‖ₑ ∂X.μ ≤ ∫⁻ w, F w * RadialSlabIntegral X D w ∂X.μ := lintegral_mono fun w => by
          rw [enorm_mul, enorm_nn ENNReal.toReal_nonneg]
          gcongr
          exact ENNReal.ofReal_toReal_le
      _ < ⊤ := by
          rw [lintegral_mul_radialSlabIntegral X hL hD F hFm hFinv]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDfin
  have hQF := ((hQ K N X D 0 0 hD (closedZ X true) (closedZ X false)).2 0 (equivariant_zero_form X false)).2.2
  set Fq : X.H → FiniteAdelicGeneralLinear₂ K N → ℂ := fun x a =>
    G (x, (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) * (TR (x, (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) : ℂ) with hFq
  have hFqU : ∀ a, ∀ u ∈ X.U, ∀ x, Fq x (a * u) = Fq x a := by
    intro a u hu x
    simp only [hFq, QuotientGroup.mk_mul_of_mem a hu]
  have hceq : (fun z : X.Z => X.cone.indicator (Fq · z.2.out) z.1) = fun w => G w * (TR w : ℂ) := by
    funext z
    by_cases hz : z.1 ∈ X.cone
    · rw [Set.indicator_of_mem hz]
      simp only [hFq, QuotientGroup.out_eq']
    · rw [Set.indicator_of_notMem hz]
      simp [hTR, Tw_zero X hD z hz]
  have hQ' := hQF Fq hFqU (by rw [hceq]; exact hGT)
  rw [hceq] at hQ'
  have hmain : ∫ z in X.slab D, rad X G z ∂X.μ =
      (∫ z in D, G z ∂X.μ) * ((((N * Fintype.card X.Φ : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
    calc ∫ z in X.slab D, rad X G z ∂X.μ
        = ∫ r in Set.Ioi (0 : ℝ), (∫ z in X.slab D, f (z, r) ∂X.μ) :=
          integral_integral_swap (f := fun z r => f (z, r)) hfi
      _ = ∫ r in Set.Ioi (0 : ℝ), (∫ w, h (r, w) ∂X.μ) := setIntegral_congr_fun measurableSet_Ioi hP4
      _ = ∫ w, (∫ r in Set.Ioi (0 : ℝ), h (r, w)) ∂X.μ := integral_integral_swap (f := fun r w => h (r, w)) hhi
      _ = ∫ w, G w * (TR w : ℂ) ∂X.μ := integral_congr_ae (Eventually.of_forall hP6)
      _ = ∫ z in D, G z * ((((N * Fintype.card X.Φ : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) ∂X.μ := by
          rw [hQ']
          refine setIntegral_congr_fun hD.1 fun z hz => ?_
          have hzc := hD.2.1 z hz
          have e1 : ∀ g : GL (Fin N) K, (((Algebra.norm ℚ g.val.det : ℚ) ^ 2 : ℂ) ^ ((N : ℂ) / 2)) *
              Fq (X.act g z.1) (iK K N g * z.2.out) = G z * (TR (ArtinGaloisProofs.StabilizerFiniteness.mv X g z) : ℂ) := by
            intro g
            rw [← detAct_holds K N X g, ← det_eq X g]
            have hmk : (QuotientGroup.mk (iK K N g * z.2.out) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = iK K N g • z.2 := by
              rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
            simp only [hFq, hmk]
            rw [hinv g z hzc, mul_assoc]
            rfl
          have hne : ∀ g : GL (Fin N) K, RadialSlabIntegral X D (ArtinGaloisProofs.StabilizerFiniteness.mv X g z) ≠ ⊤ := fun g =>
            ne_top_of_le_ne_top (by rw [Tw_sum X hD z hz]; exact ENNReal.ofReal_ne_top)
              (ENNReal.le_tsum (f := fun g => RadialSlabIntegral X D (ArtinGaloisProofs.StabilizerFiniteness.mv X g z)) g)
          rw [tsum_congr e1, tsum_mul_left, ← Complex.ofReal_tsum]
          simp only [hTR]
          rw [← ENNReal.tsum_toReal_eq hne, Tw_sum X hD z hz, ENNReal.toReal_ofReal (inv_nonneg.2 hc0.le)]
      _ = (∫ z in D, G z ∂X.μ) * ((((N * Fintype.card X.Φ : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := integral_mul_const _ _
  have hc1 : ((N * Fintype.card X.Φ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (card_pos X).ne'
  have e : ((((N * Fintype.card X.Φ : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) = ((N * Fintype.card X.Φ : ℕ) : ℂ)⁻¹ := by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hmain, kk, e, mul_comm, mul_assoc, inv_mul_cancel₀ hc1, mul_one]

end ArtinGaloisProofs.RayFormEdgeVectors
