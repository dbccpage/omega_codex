import Gln.Functoriality.TensorProducts.RelationToCuspForms.InvariantBumps
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.TensorBumps
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections RankinSelbergTheory La
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (Cc glL)
theorem loc {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {U : Set (G 𝕜 n)} (hU : U ∈ 𝓝 (1 : G 𝕜 n)) {h : Fn 𝕜 n} (hc : Continuous h) (h1 : h 1 ≠ 0) :
    ∃ b : SquareMatrix₁₀ 𝕜 n → ℝ, ContDiff ℝ ∞ b ∧ (∀ M, 0 ≤ b M) ∧ HasCompactSupport (fun g : G 𝕜 n => b g.val) ∧ (∃ g : G 𝕜 n, b g.val ≠ 0) ∧
      (∀ g : G 𝕜 n, b g.val ≠ 0 → g ∈ U) ∧ Cc (fun g : G 𝕜 n => ((b g.val : ℝ) : ℂ)) ∧ RightConvolution₅ (fun g => ((b g.val : ℝ) : ℂ)) h 1 ≠ 0 := by
  have p : 0 < ‖h 1‖ := norm_pos_iff.2 h1
  have u1 : ∀ᶠ g in 𝓝 (1 : G 𝕜 n), ‖h g - h 1‖ ≤ ‖h 1‖ / 2 :=
    ((hc.sub continuous_const).norm.tendsto' 1 0 (by simp)).eventually_le_const (by positivity)
  obtain ⟨b, bd, b0, -, bs, b1, bU⟩ := exists_invariant_bump (inter_mem hU u1)
  refine ⟨b, bd, b0, bs, ?_, fun g hg => (bU g hg).1,
    ⟨Complex.continuous_ofReal.comp (bd.continuous.comp Units.continuous_val), bs.comp_left (g := Complex.ofReal) rfl⟩, fun z => ?_⟩
  · by_contra q
    push Not at q
    simp [q] at b1
  · have := bump_near bd.continuous b0 bs b1 hc fun g hg => (bU g hg).2
    rw [z, zero_sub, norm_neg] at this
    linarith
theorem nz_of {X : Type} [MeasurableSpace X] {μ : Measure X} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (b : X → ℝ) (F : X → E) (v : E) (hb0 : ∀ x, 0 ≤ b x) (hI : Integrable b μ) (hIF : Integrable (fun x => (b x : ℂ) • F x) μ)
    (hpos : 0 < ∫ x, b x ∂μ) (hv : v ≠ 0) (hF : ∀ x, b x ≠ 0 → ‖F x - v‖ ≤ ‖v‖ / 2) : ∫ x, (b x : ℂ) • F x ∂μ ≠ 0 := by
  intro z
  have iv : Integrable (fun x => (b x : ℂ) • v) μ := hI.ofReal.smul_const v
  have e1 : ∫ x, (b x : ℂ) • F x ∂μ = ∫ x, (b x : ℂ) • (F x - v) ∂μ + ((∫ x, b x ∂μ : ℝ) : ℂ) • v := by
    simp only [smul_sub]
    rw [integral_sub hIF iv, integral_smul_const, integral_complex_ofReal, sub_add_cancel]
  have bd : ‖∫ x, (b x : ℂ) • (F x - v) ∂μ‖ ≤ ∫ x, b x * (‖v‖ / 2) ∂μ :=
    norm_integral_le_of_norm_le (hI.mul_const _) (.of_forall fun x => by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hb0 x)]
      by_cases h : b x = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (hF x h) (hb0 x))
  rw [integral_mul_const] at bd
  rw [e1, add_eq_zero_iff_eq_neg] at z
  rw [z, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le] at bd
  have : 0 < ‖v‖ := norm_pos_iff.2 hv
  nlinarith
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_tensorBump_integral_ne_zero (ν : Measure (ArchimedeanGL₃ K m)) [ν.IsHaarMeasure] (E : SymplecticTransfer.URep (ArchimedeanGL₃ K m)) (x : E.E) (h : RP K → Fn ℝ m) (h' : CP K → Fn ℂ m)
    (x0 : x ≠ 0) (hh : ∀ w, Continuous (h w) ∧ h w 1 ≠ 0) (hh' : ∀ w, Continuous (h' w) ∧ h' w 1 ≠ 0) :
    ∃ (a : ArchimedeanMatrixAlgebra₂ K m → ℂ) (κ : RP K → Fn ℝ m) (κ' : CP K → Fn ℂ m), (glL (RP K) (CP K) m).Test a ∧
      (∀ y, a (rI y) = archimedeanPureTensor κ κ' y) ∧ (∀ w, Cc (κ w) ∧ RightConvolution₅ (κ w) (h w) 1 ≠ 0) ∧ (∀ w, Cc (κ' w) ∧ RightConvolution₅ (κ' w) (h' w) 1 ≠ 0) ∧
      ∫ g, a (rI g) • E.ρ g x ∂ν ≠ 0 := by
  have p1 : 0 < ‖x‖ := norm_pos_iff.2 x0
  have c1 : Continuous fun g => E.ρ g x := E.cont x
  have u1 : ∀ᶠ g in 𝓝 (1 : ArchimedeanGL₃ K m), ‖E.ρ g x - x‖ ≤ ‖x‖ / 2 :=
    ((c1.sub continuous_const).norm.tendsto' 1 0 (by simp)).eventually_le_const (by positivity)
  obtain ⟨A, hA, B, hB, sAB⟩ := mem_nhds_prod_iff.1 u1
  rw [nhds_pi, Filter.mem_pi] at hA hB
  obtain ⟨I, -, U, hU, sU⟩ := hA
  obtain ⟨I', -, U', hU', sU'⟩ := hB
  choose b bd b0 bs bn bU bc br using fun w => loc (hU w) (hh w).1 (hh w).2
  choose b' bd' b0' bs' bn' bU' bc' br' using fun w => loc (hU' w) (hh' w).1 (hh' w).2
  choose y hy using bn
  choose y' hy' using bn'
  let α : ArchimedeanMatrixAlgebra₂ K m → ℝ := fun M => (∏ w, b w (M.1 w)) * ∏ w, b' w (M.2 w)
  have eα : ∀ g : ArchimedeanGL₃ K m, α (rI g) = (∏ w, b w (g.1 w).val) * ∏ w, b' w (g.2 w).val := fun g => rfl
  have dα : ContDiff ℝ ∞ α := (contDiff_prod fun w _ => (bd w).comp ((contDiff_apply ℝ _ w).comp contDiff_fst)).mul
    (contDiff_prod fun w _ => (bd' w).comp ((contDiff_apply ℝ _ w).comp contDiff_snd))
  have ne : ∀ g : ArchimedeanGL₃ K m, α (rI g) ≠ 0 → (∀ w, b w (g.1 w).val ≠ 0) ∧ ∀ w, b' w (g.2 w).val ≠ 0 := fun g hg => by
    rw [eα] at hg
    exact ⟨fun w => Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hg) w (Finset.mem_univ w),
      fun w => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hg) w (Finset.mem_univ w)⟩
  have cs : HasCompactSupport fun g : ArchimedeanGL₃ K m => α (rI g) :=
    HasCompactSupport.intro ((isCompact_univ_pi fun w => bs w).prod (isCompact_univ_pi fun w => bs' w)) fun g hg => by
      by_contra q
      exact hg ⟨fun w _ => subset_tsupport _ ((ne g q).1 w), fun w _ => subset_tsupport _ ((ne g q).2 w)⟩
  have cα : Continuous fun g : ArchimedeanGL₃ K m => α (rI g) := dα.continuous.comp ArchimedeanWhittakerTheory.continuous_toMatrixAlgebra₂
  have α0 : ∀ g : ArchimedeanGL₃ K m, 0 ≤ α (rI g) := fun g =>
    mul_nonneg (Finset.prod_nonneg fun w _ => b0 w _) (Finset.prod_nonneg fun w _ => b0' w _)
  have cs' : HasCompactSupport fun g : ArchimedeanGL₃ K m => ((α (rI g) : ℝ) : ℂ) := cs.comp_left (g := Complex.ofReal) rfl
  refine ⟨fun M => (α M : ℂ), fun w g => (b w g.val : ℂ), fun w g => (b' w g.val : ℂ), ⟨Complex.ofRealCLM.contDiff.comp dα, cs'⟩,
    fun g => by simp only [eα, archimedeanPureTensor]; push_cast; rfl, fun w => ⟨bc w, br w⟩, fun w => ⟨bc' w, br' w⟩, ?_⟩
  refine nz_of (fun g => α (rI g)) _ x α0 (cα.integrable_of_hasCompactSupport cs)
    (((Complex.continuous_ofReal.comp cα).smul c1).integrable_of_hasCompactSupport cs'.smul_right)
    (cα.integral_pos_of_hasCompactSupport_nonneg_nonzero cs α0 (x := (y, y')) ?_) x0 fun g hg => ?_
  · rw [eα]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ => hy w) (Finset.prod_ne_zero_iff.2 fun w _ => hy' w)
  · exact sAB (mk_mem_prod (sU fun w _ => bU w _ ((ne g hg).1 w)) (sU' fun w _ => bU' w _ ((ne g hg).2 w)))
end FontaineMazurTheory.Z.TensorBumps
