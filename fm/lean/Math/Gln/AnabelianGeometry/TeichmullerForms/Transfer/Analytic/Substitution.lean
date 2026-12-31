import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Trace

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set Metric MeasureTheory
open scoped ENNReal

variable {d : ℕ}

theorem measurePreserving_withDensity_det {M N : RiemannDomain d} (Φ : M ≃ₜ N)
    (h : ∀ p, SmoothAt ℝ (fun q => N.proj (Φ q)) p) : MeasurePreserving Φ.symm volume
      (volume.withDensity fun p => .ofReal |(diff (fun q => N.proj (Φ q)) p).det|) := by
  choose r' hr' hs' using fun p => exists_isSection_sheet (Φ p)
  choose r hr hs hsub using fun p => exists_isSection_subset (Φ.continuous.tendsto p
    ((hs' p).isOpen_image.mem_nhds ⟨_, mem_ball_self (hr' p), sheet_proj _⟩))
  obtain ⟨T, hT, hU⟩ := TopologicalSpace.countable_cover_nhds fun p =>
    (hs p).isOpen_image.mem_nhds ⟨_, mem_ball_self (hr p), sheet_proj p⟩
  refine ⟨Φ.symm.measurable, Measure.ext_of_biUnion_eq_univ hT hU fun p _ =>
    (Measure.restrict_congr_meas (hs p).isOpen_image.measurableSet).2 fun A hAs hA => ?_⟩
  have hB := Φ.symm.measurable hA
  have hBs : Φ.symm ⁻¹' A ⊆ sheet (Φ p) '' ball (N.proj (Φ p)) (r' p) := fun q hq => by simpa using hsub p (hAs hq)
  have hinv q (hq : q ∈ A) : sheet (Φ p) (N.proj (Φ q)) = Φ q ∧ N.proj (Φ q) ∈ ball (N.proj (Φ p)) (r' p) := by
    obtain ⟨x, hx, he⟩ := hsub p (hAs hq)
    rw [← he, (hs' p).proj_eq x hx]
    exact ⟨rfl, hx⟩
  have key := lintegral_abs_det_fderiv_eq_addHaar_image volume ((hs p).measurableSet_preimage hA)
    (f := fun x => N.proj (Φ (sheet p x))) (f' := fun x => diff (fun q => N.proj (Φ q)) (sheet p x))
    (fun x hx => (hs p).diff_eq (f := fun q => N.proj (Φ q)) hx.2 ▸
      ((((hs p).smoothAt_iff hx.2).1 (h _)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    fun x hx y hy he => (hs p).injOn hx.2 hy.2
      (Φ.injective ((hinv _ hx.1).1.symm.trans ((congrArg _ he).trans (hinv _ hy.1).1)))
  rw [Measure.map_apply Φ.symm.measurable hA, ← Measure.restrict_eq_self _ hBs, ← (hs' p).map_volume,
    Measure.map_apply_of_aemeasurable (hs' p).aemeasurable hB, Measure.restrict_apply' measurableSet_ball,
    withDensity_apply _ hA, ← Measure.restrict_restrict_of_subset hAs, ← lintegral_indicator hA, (hs p).lintegral_image]
  convert key.symm using 1
  · refine congrArg _ (Subset.antisymm (fun y hy => ?_) ?_)
    · obtain ⟨x, hx, he⟩ := hAs hy.1
      exact ⟨x, ⟨by simpa [he] using hy.1, hx⟩, by simp [he, (hs' p).proj_eq y hy.2]⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨by simpa [(hinv _ hx.1).1] using hx.1, (hinv _ hx.1).2⟩
  · rw [← lintegral_indicator ((hs p).measurableSet_preimage hA), ← lintegral_indicator measurableSet_ball,
      inter_comm, ← indicator_indicator]
    rfl

namespace AffineModel
variable {F : Type} [Field F] [Algebra Qbar F] {C : Coordinates F d} (ι : Qbar →+* ℂ) (R : AffineModel C)

theorem exists_superset {S : Set F} (hS : S.Finite) : ∃ R' : AffineModel C, R.ring ≤ R'.ring ∧ S ⊆ R'.ring := by
  obtain ⟨G, hG⟩ := R.fg
  have hU := (hS.union G.finite_toSet).union (finite_range C.x)
  obtain ⟨R', -, h⟩ := exists_affineModel (C := C) (IntermediateField.fg_adjoin_of_finite hU)
    (fun i => IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)) hU (IntermediateField.subset_adjoin _ _)
  exact ⟨R', hG ▸ Algebra.adjoin_le fun f hf => (h f (.inl (.inr hf))).1, fun f hf => (h f (.inl (.inl hf))).1⟩

theorem ae_exists_embedding : ∀ᵐ p : R.domain ι, ∃ σ : F →+* ℂ,
    (∀ c, σ (algebraMap Qbar F c) = ι c) ∧ ∀ f ∈ R.ring, value f p = σ f := by
  have := C.countable
  have : Algebra.IsAlgebraic R.ring F := ⟨fun f =>
    (C.isTranscendenceBasis.isAlgebraic.1 f).tower_top_of_subalgebra_le R.adjoin_le⟩
  filter_upwards [ae_all_iff.2 fun f : R.ring => eventually_imp_distrib_left.2 (ae_value_ne_zero (ι := ι) f.2)] with p hp
  let := (eval p).toAlgebra
  have : FaithfulSMul R.ring ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((injective_iff_map_eq_zero _).2 fun f h => Subtype.ext (not_imp_not.1 (hp f) h))
  have σ : F →ₐ[R.ring] ℂ := IsAlgClosed.lift
  exact ⟨σ, fun c => (σ.commutes (algebraMap Qbar R.ring c)).trans (value_algebraMap p c),
    fun f hf => (σ.commutes ⟨f, hf⟩).symm⟩

theorem exists_change (C' : Coordinates F d) (hx : ∀ i, C'.x i ∈ R.ring) (hD : ∀ i j, C'.D i (C.x j) ∈ R.ring) :
    ∃ (R' : AffineModel C') (Φ : R.domain ι ≃ₜ R'.domain ι), R.ring ≤ R'.ring ∧ (∀ f p, value f (Φ p) = value f p) ∧
      ∀ G : R'.domain ι → ℝ, Integrable G ↔ Integrable fun p => G (Φ p) * ‖value (C.jacobian C'.x) p‖ ^ 2 := by
  let R' : AffineModel C' := ⟨R.ring, R.fg, hx, fun i f hf =>
    C.derivation_apply (C'.D i) f ▸ sum_mem fun j _ => mul_mem (hD i j) (R.D_mem j f hf)⟩
  let Φ : R.domain ι ≃ₜ R'.domain ι := Homeomorph.refl (R.homs ι)
  have hs p : SmoothAt ℝ (fun q => (R'.domain ι).proj (Φ q)) p := smoothAt_pi.2 fun i => (smoothAt_value p (C'.x i)).real
  have hdet p : |(diff (fun q => (R'.domain ι).proj (Φ q)) p).det| = ‖value (C.jacobian C'.x) p‖ ^ 2 := by
    let J : Matrix (Fin d) (Fin d) R.ring := .of fun i j => ⟨_, R.D_mem i _ (hx j)⟩
    have h1 : (diff (fun q => (R'.domain ι).proj (Φ q)) p).toLinearMap =
        ((eval p).mapMatrix J).transpose.toLin'.restrictScalars ℝ := LinearMap.ext fun ξ => funext fun j =>
      (diff_comp ξ (hs p) (hasFDerivAt_apply j ((R'.domain ι).proj (Φ p)))).symm.trans (diff_value p (hx j) ξ)
    have h2 : J.det.1 = C.jacobian C'.x := R.ring.val.map_det J
    rw [ContinuousLinearMap.det, h1, LinearMap.det_restrictScalars, LinearMap.det_toLin', Matrix.det_transpose,
      ← RingHom.map_det, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, abs_sq, ← h2]
    rfl
  refine ⟨R', Φ, le_rfl, fun _ _ => rfl, fun G => ?_⟩
  have := (measurePreserving_withDensity_det Φ hs).integrable_comp_emb Φ.symm.measurableEmbedding (g := G ∘ Φ)
  simp only [hdet] at this
  rw [integrable_withDensity_iff (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)] at this
  simpa [Function.comp_def] using this

variable {ι R}

theorem integrable_restrict_iff {R' : AffineModel C} (h : R.ring ≤ R'.ring) {G : R.domain ι → ℝ} (hG : Measurable G) :
    Integrable (fun p => G (restrict h p)) ↔ Integrable G := by
  classical
  have hπ := isMorphism_restrict (ι := ι) h
  have hG' : Measurable fun p => G (restrict h p) := hG.comp hπ.continuous.measurable
  simp only [Integrable, hG.aestronglyMeasurable, hG'.aestronglyMeasurable, true_and, HasFiniteIntegral]
  rw [lintegral_eq_lintegral_sum hG'.enorm]
  refine ⟨lt_of_le_of_lt ?_, fun hi => ?_⟩
  · obtain ⟨A, hae, hA, hσ⟩ := (R.ae_exists_embedding ι).exists_measurable_mem
    rw [← lintegral_congr_ae (eventually_of_mem hae fun p hp => indicator_of_mem hp (‖G ·‖ₑ)),
      lintegral_eq_lintegral_sum (hG.enorm.indicator hA)]
    refine lintegral_mono fun x => le_trans ?_ (Finset.sum_image_le_of_nonneg (f := (‖G ·‖ₑ)) fun _ _ => zero_le)
    simp only [indicator_apply, ← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset fun p hp => ?_
    obtain ⟨σ, h1, h2⟩ := hσ p (Finset.mem_filter.1 hp).2
    obtain ⟨q, hq⟩ := exists_eval_eq (R := R') (σ.comp R'.ring.val.toRingHom) h1
    obtain rfl : restrict h q = p := ext_value fun f hf => by
      rw [value_restrict h q hf, h2 f hf]; exact congr($hq ⟨f, h hf⟩)
    exact Finset.mem_image_of_mem _ (by simpa [hπ.proj_eq] using (Finset.mem_filter.1 hp).1)
  · obtain ⟨n, hn⟩ := R'.exists_card_fibre_le ι
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) hi)
    rw [lintegral_eq_lintegral_sum hG.enorm, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun x => ?_
    grw [← hn x, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p hp => Finset.single_le_sum (f := (‖G ·‖ₑ)) (fun _ _ => zero_le)
      (by simpa [hπ.proj_eq] using hp)

end AffineModel

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
