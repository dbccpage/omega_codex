import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.WeightedSeminorms
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.ProductHaarMeasure
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.Ker
open AutomorphicRepresentationsGL RankinSelbergTheory RankinSelbergTheory.A1
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem det_bd {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : A →L[ℝ] A, |L.det| ≤ C * (1 + ‖L‖) ^ Module.finrank ℝ A := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : A →L[ℝ] A) 1).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.continuousOn
  refine ⟨|C|, abs_nonneg _, fun L => ?_⟩
  have p : 0 < 1 + ‖L‖ := by positivity
  have := hC ((1 + ‖L‖)⁻¹ • L) (by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ p]; linarith)
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, norm_mul, Real.norm_of_nonneg (by positivity),
    inv_pow, inv_mul_le_iff₀ (by positivity), mul_comm] at this
  exact this.trans (by gcongr; exact le_abs_self C)
section
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {r : G →* A}
def jD (r : G →* A) (g : G) : ℝ := |(ContinuousLinearMap.mul ℝ A (r g⁻¹)).det|
theorem det_mu (a b : A) : (ContinuousLinearMap.mul ℝ A (a * b)).det =
    (ContinuousLinearMap.mul ℝ A a).det * (ContinuousLinearMap.mul ℝ A b).det := by
  simp only [ContinuousLinearMap.det, ← map_mul]
  congr 1
  exact LinearMap.ext fun x => mul_assoc a b x
theorem det_on : (ContinuousLinearMap.mul ℝ A 1).det = 1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_id (A := ℝ) (M := A)]
  congr 1
  exact LinearMap.ext fun x => one_mul x
theorem det_mulLeft_inv_mul_det_mulLeft (g : G) : (ContinuousLinearMap.mul ℝ A (r g⁻¹)).det *
    (ContinuousLinearMap.mul ℝ A (r g)).det = 1 := by rw [← det_mu, ← map_mul, inv_mul_cancel, map_one, det_on]
theorem int_gen (hv : IsOpenEmbedding r) (ν : Measure G) [ν.IsHaarMeasure] :
    ∃ s : ℕ, Integrable (fun g => ((1 + ‖r g‖ + ‖r g⁻¹‖) ^ s)⁻¹) ν := by
  borelize A
  let lam : Measure A := Measure.addHaar
  have jc : Continuous (jD r) := (ContinuousLinearMap.continuous_det.comp
    ((ContinuousLinearMap.mul ℝ A).continuous.comp (hv.continuous.comp continuous_inv))).abs
  have hH : (GodementJacquetTestFunction₂.PullbackDensityMeasure lam r (jD r)).IsHaarMeasure := GodementJacquetTestFunction₂.haar_of hv jc
    (fun g => abs_pos.2 (left_ne_zero_of_mul_eq_one (det_mulLeft_inv_mul_det_mulLeft g)))
    (fun a b => by rw [jD, _root_.mul_inv_rev, map_mul, det_mu, abs_mul, mul_comm]; rfl)
    (L := fun g x => r g * x) (fun g => (continuous_const.mul continuous_id).measurable) (fun a g => (map_mul ..).symm)
    (fun a x => by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]) fun a => by
      have := Measure.map_linearMap_addHaar_eq_smul_addHaar lam (f := (ContinuousLinearMap.mul ℝ A (r a) : _ →ₗ[ℝ] _))
        (right_ne_zero_of_mul_eq_one (det_mulLeft_inv_mul_det_mulLeft a))
      rw [jD, eq_inv_of_mul_eq_one_left (det_mulLeft_inv_mul_det_mulLeft a)]
      exact this
  obtain ⟨c, hc, e⟩ := SymplecticTransfer.haar_eq_smul ν (GodementJacquetTestFunction₂.PullbackDensityMeasure lam r (jD r))
  obtain ⟨C, C0, hC⟩ := det_bd (A := A)
  set d := Module.finrank ℝ A
  refine ⟨d + (d + 1), ?_⟩
  rw [e]
  refine Integrable.smul_measure_nnreal ?_
  have jm : Measurable fun g => ENNReal.ofReal (jD r g) := ENNReal.measurable_ofReal.comp jc.measurable
  rw [GodementJacquetTestFunction₂.PullbackDensityMeasure, integrable_withDensity_iff_integrable_smul' jm (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have I : Integrable (fun x : A => (1 + ‖x‖) ^ (-((d + 1 : ℕ) : ℝ))) lam :=
    integrable_one_add_norm (by push_cast; exact lt_add_one _)
  have J : Integrable (fun g : G => (1 + ‖r g‖) ^ (-((d + 1 : ℕ) : ℝ))) (lam.comap r) := by
    have := I.integrableOn (s := range r)
    rw [IntegrableOn, ← hv.measurableEmbedding.map_comap, hv.measurableEmbedding.integrable_map_iff] at this
    exact this
  have hc : Continuous fun g => 1 + ‖r g‖ + ‖r g⁻¹‖ :=
    (continuous_const.add hv.continuous.norm).add (hv.continuous.comp continuous_inv).norm
  refine (J.const_mul C).mono' (jm.ennreal_toReal.smul
    (hc.pow _).measurable.inv).aestronglyMeasurable (.of_forall fun g => ?_)
  set h := 1 + ‖r g‖ + ‖r g⁻¹‖ with hh
  have p : 0 < h := by positivity
  have a : 1 + ‖r g‖ ≤ h := le_add_of_nonneg_right (norm_nonneg _)
  have b : jD r g ≤ C * h ^ d := (hC _).trans (by
    gcongr
    have := ContinuousLinearMap.opNorm_mul_apply_le ℝ A (r g⁻¹)
    linarith [norm_nonneg (r g)])
  have j0 : 0 ≤ jD r g := abs_nonneg _
  rw [ENNReal.toReal_ofReal j0, smul_eq_mul, Real.norm_of_nonneg (by positivity),
    Real.rpow_neg (by positivity), Real.rpow_natCast]
  calc _ ≤ C * h ^ d * (h ^ (d + (d + 1)))⁻¹ := by gcongr
    _ = C * (h ^ (d + 1))⁻¹ := by field_simp; ring
    _ ≤ _ := by gcongr
end
theorem htInt : HtInt := fun K _ _ m ν hν => int_gen (A := ArchimedeanMatrixAlgebra₂ K m) (r := rI) ⟨isEmbedding_rI, isOpen_range_rI⟩ ν
end ArchimedeanWhittakerTheory.Ker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.Ker
open AutomorphicRepresentationsGL RankinSelbergTheory RankinSelbergTheory.A1
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct)
open SymplecticTransfer (UniT supA eA)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk LeadingInclusionMatrix upperLeftEmbedMatrix)
theorem uh {k : ℕ} (hk : k < m) (a : EuclideanModel (Fin k → ArchimedeanCompletionProduct K) ≃L[ℝ] (Fin k → ArchimedeanCompletionProduct K)) : HasLinearHeightGrowth fun y => ιK K m (xk hk (a y)) := by
  let e := eK K m
  let L0 : EuclideanModel (Fin k → ArchimedeanCompletionProduct K) →ₗ[ℝ] ArchimedeanMatrixAlgebra₂ K m :=
    { toFun := fun y => e.l (vecMulVec (LeadingInclusionMatrix (ArchimedeanCompletionProduct K) m k *ᵥ a y) (Pi.single ⟨k, hk⟩ 1))
      map_add' := fun a b => by simp [mulVec_add, add_vecMulVec]
      map_smul' := fun a b => by simp [mulVec_smul, smul_vecMulVec] }
  let L := LinearMap.toContinuousLinearMap L0
  have v : ∀ y, rI (e.ι (xk hk (a y))) = 1 + L y := fun y => by simp [e.val, LocalHarmonicAnalysis.MirabolicRankinSelberg.xk_val_eq_xM, LocalHarmonicAnalysis.MirabolicRankinSelberg.xM, L, L0]
  obtain ⟨c, c0, hc⟩ := L.isBoundedLinearMap.bound
  refine ⟨(ud e hk a).1, 1 + 2 * ‖(1 : ArchimedeanMatrixAlgebra₂ K m)‖ + 2 * c, fun y => ?_⟩
  change ht (e.ι _) ≤ _
  rw [ht, ← map_inv, LocalHarmonicAnalysis.MirabolicRankinSelberg.columnUnipotent_inv, ← map_neg, v, v]
  have h1 := (norm_add_le 1 (L y)).trans (add_le_add_right (hc y) _)
  have h2 := (norm_add_le 1 (L (-y))).trans (add_le_add_right (hc (-y)) _)
  rw [norm_neg] at h2
  nlinarith [norm_nonneg y, norm_nonneg (1 : ArchimedeanMatrixAlgebra₂ K m), mul_nonneg (norm_nonneg y) (norm_nonneg (1 : ArchimedeanMatrixAlgebra₂ K m))]
variable {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure]
theorem step (b : Bool) {k : ℕ} (hk : k < m) {s : (Fin k → ArchimedeanCompletionProduct K) → Matrix (Fin k) (Fin k) (ArchimedeanCompletionProduct K)} {K0 : Set (Fin k → ArchimedeanCompletionProduct K)}
    (hs : ContDiff ℝ ∞ s) (hK : IsCompact K0) (hu : ∀ x ∈ K0, IsUnit (s x)) {Φ : (Fin k → ArchimedeanCompletionProduct K) → ℂ} (P1 : ContDiff ℝ ∞ Φ)
    (P2 : tsupport Φ ⊆ K0) {f} (h : IsSmoothKernelFamily f) : ∃ f', IsSmoothKernelFamily f' ∧ ∀ z w, Continuous w → IsPolynomiallyBounded w → IsArchimedeanUnipotentEquivariant b w → ∀ g : GL (Fin k) (ArchimedeanCompletionProduct K),
      RR ν (f' z) w (ιK K m (emb hk.le g)) = Φ (eA k _ ᵥ* g.val) *
        RR ν (f z) w (ιK K m (emb hk.le (g * (toGL (s (eA k _ ᵥ* g.val)))⁻¹))) := by
  obtain ⟨a, ha⟩ := ex_dual (trK_isND (K := K) b) k
  have Q := qd (eK K m) hk.le hs hK hu
  have U := uh hk a
  have P : IsBumpSupportedIn (euclideanModelEquiv (ArchimedeanCompletionProduct K) k ⁻¹' K0) fun x => Φ (euclideanModelEquiv (ArchimedeanCompletionProduct K) k x) := ⟨P1.comp (euclideanModelEquiv (ArchimedeanCompletionProduct K) k).contDiff,
    (tsupport_comp_subset_preimage Φ (euclideanModelEquiv (ArchimedeanCompletionProduct K) k).continuous).trans (preimage_mono P2)⟩
  refine ⟨_, h.st Q P U, fun z w hc hp hn g => ?_⟩
  rw [RR_st_eq_mul_RR htInt h Q P U hc hp z (ξ := (euclideanModelEquiv (ArchimedeanCompletionProduct K) k).symm (eA k _ ᵥ* g.val))]
  · simp [euclideanGLParametrisation, eK]
  · intro y x
    rw [← map_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.embed_mul_columnUnipotent, map_mul, mul_assoc, hn _ (inN_archimedeanInclusion (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ _)), cb_iota_eq_cH, cH, LocalHarmonicAnalysis.MirabolicRankinSelberg.supA_xk_eq_dotProduct, ee, inner_neg_left,
      neg_neg, ← ha, ContinuousLinearEquiv.apply_symm_apply, dotProduct_comm, dotProduct_mulVec]
variable (ν) in
def KernelReductionStep (b : Bool) (k : ℕ) (hk : k ≤ m) : Prop := ∃ F : GL (Fin k) (ArchimedeanCompletionProduct K) → ℂ, F 1 = 1 ∧ ∀ f, IsSmoothKernelFamily f → ∃ f', IsSmoothKernelFamily f' ∧
  ∀ z w, Continuous w → IsPolynomiallyBounded w → IsArchimedeanUnipotentEquivariant b w → ∀ g, RR ν (f' z) w (ιK K m (emb hk g)) = F g * RR ν (f z) w 1
theorem rightConvolution_unipotent_mul {b φ} {w : ArchimedeanGL₃ K m → ℂ} (hn : IsArchimedeanUnipotentEquivariant b w) {u} (hu : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsArchimedeanUnitriangular u) (g) : RR ν φ w (u * g) = cb b u * RR ν φ w g := by
  simp only [RR, mul_assoc, hn u hu, ← integral_const_mul, mul_left_comm]
theorem kernelReductionStep_succ (b : Bool) (k : ℕ) (hkm : k + 1 < m) (IH : KernelReductionStep ν b k (by omega)) : KernelReductionStep ν b (k + 1) hkm.le := by
  obtain ⟨F, F1, IH⟩ := IH
  set O := {x : Fin (k + 1) → ArchimedeanCompletionProduct K | IsUnit (sS k x)}
  have Oo : IsOpen O := unit_open (contDiff_sS k)
  have eU : eA (k + 1) (ArchimedeanCompletionProduct K) ∈ O := by simp [O, lastRowMatrix_lastBasis]
  obtain ⟨β, β1, β2, β3, -, β4⟩ := exists_contDiff_tsupport_subset (n := ⊤) (Oo.mem_nhds eU)
  set Φ : (Fin (k + 1) → ArchimedeanCompletionProduct K) → ℂ := fun x => (β x : ℂ)
  have Φsu : tsupport Φ ⊆ tsupport β := tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero β
  have ky : ∀ h : GL (Fin (k + 1)) (ArchimedeanCompletionProduct K), ∃ g' u', (h = 1 → g' = 1 ∧ u' = 0) ∧ (IsUnit (sS k (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val)) →
      h * (toGL (sS k (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val)))⁻¹ = xk (Nat.lt_succ_self k) u' * emb (Nat.le_succ k) g') := fun h => by
    by_cases e : h = 1
    · exact ⟨1, 0, fun _ => ⟨rfl, rfl⟩, fun _ => by simp [e, lastRowMatrix_lastBasis, toGL_one, LocalHarmonicAnalysis.MirabolicRankinSelberg.xk_map_zero]⟩
    by_cases x : IsUnit (sS k (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val))
    · obtain ⟨g', u', e'⟩ := key k h x
      exact ⟨g', u', fun a => (e a).elim, fun _ => e'⟩
    · exact ⟨1, 0, fun a => (e a).elim, fun a => (x a).elim⟩
  choose g' u' k1 k2 using ky
  refine ⟨fun h => Φ (eA _ _ ᵥ* h.val) * (cb b (ιK K m (emb hkm.le (xk (Nat.lt_succ_self k) (u' h)))) * F (g' h)), ?_,
    fun f hf => ?_⟩
  · simp [(k1 1 rfl).1, (k1 1 rfl).2, LocalHarmonicAnalysis.MirabolicRankinSelberg.xk_map_zero, F1, cb_one_eq_one, Φ, β4]
  obtain ⟨f1, h1, e1⟩ := IH f hf
  obtain ⟨f2, h2, e2⟩ := step (ν := ν) b hkm (contDiff_sS k) β2 (fun x hx => β1 hx) (Complex.ofRealCLM.contDiff.comp β3) Φsu h1
  refine ⟨f2, h2, fun z w hc hp hn h => (e2 z w hc hp hn h).trans ?_⟩
  by_cases x : IsUnit (sS k (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val))
  · rw [k2 h x, map_mul, map_mul, rightConvolution_unipotent_mul hn (inN_archimedeanInclusion (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ _))), LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb, e1 z w hc hp hn]
    simp only [mul_assoc]; rfl
  · have : β (eA (k + 1) (ArchimedeanCompletionProduct K) ᵥ* h.val) = 0 := image_eq_zero_of_notMem_tsupport fun e => x (β1 e)
    simp [Φ, this]
theorem kernelReductionStep_of_lt (b : Bool) : ∀ k (hk : k < m), KernelReductionStep ν b k hk.le := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨fun _ => 1, rfl, fun f h => ⟨f, h, fun z w _ _ _ g => by rw [emb_fin_zero, map_one, one_mul]⟩⟩
  | succ k ih => exact fun hk => kernelReductionStep_succ b k hk (ih (by omega))
theorem kf0 {a : ArchimedeanMatrixAlgebra₂ K m → ℂ} (t : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) m).Test a) :
    IsSmoothKernelFamily fun z (g : G K m) => 1 * a (rI (g * (z, 1)).1⁻¹) := by
  set φ : G K m → ℂ := fun g => a (rI g.1⁻¹)
  have c : Continuous φ := t.1.continuous.comp (isEmbedding_rI.continuous.comp continuous_fst.inv)
  have bs : ContDiffOn ℝ ∞ (fun M : ArchimedeanMatrixAlgebra₂ K m => a (Ring.inverse M)) (range rI) := t.1.comp_contDiffOn (by
    rintro _ ⟨x, rfl⟩
    exact (contDiffAt_ringInverse ℝ (rI.toHomUnits x)).contDiffWithinAt)
  have e : ∀ g : G K m, EqOn (lc φ g) (fun M => a (Ring.inverse (ContinuousLinearMap.mul ℝ _ (rI g.1) M + 0))) (range rI) := by
    rintro g _ ⟨x, rfl⟩
    simp only [localChart_matrixRealisation, ContinuousLinearMap.mul_apply', add_zero, ← map_mul, inverse_matrixRealisation, φ, Prod.fst_mul]
  have sm : Sm φ := fun g => (bs.comp (by fun_prop) (by
    rintro _ ⟨y, rfl⟩
    exact ⟨g.1 * y, by simp⟩)).congr (e g)
  have cs : HasCompactSupport fun x : ArchimedeanGL₃ K m => a (rI x⁻¹) := t.2.comp_homeomorph (Homeomorph.inv _)
  have ws : ∀ r k, ∃ B, WeightedSeminormBound r k B φ := fun r k => by
    obtain ⟨D, D1, hD⟩ := unif cs isEmbedding_rI.continuous (fun x _ => at_of isOpen_range_rI bs ⟨x, rfl⟩) k
    obtain ⟨E, hE⟩ := IsCompact.exists_bound_of_continuousOn cs ht_cont.continuousOn
    refine ⟨D * |E| ^ k * |E| ^ r, fun g i hi => ?_⟩
    have p := ht_pos g.1
    by_cases hg : g.1 ∈ tsupport fun x : ArchimedeanGL₃ K m => a (rI x⁻¹)
    · have q : ht g.1 ≤ |E| := (le_abs_self _).trans ((hE _ hg).trans (le_abs_self _))
      have q1 := (ht_one _).trans q
      rw [(((e g).eventuallyEq_of_mem (isOpen_range_rI.mem_nhds one_mem_range_matrixRealisation)).iteratedFDeriv ℝ i).eq_of_nhds]
      have e1 : ContinuousLinearMap.mul ℝ _ (rI g.1) 1 + 0 = rI g.1 := by simp
      refine (norm_aff isOpen_range_rI bs _ _ (by rw [e1]; exact ⟨_, rfl⟩) i).trans ?_
      rw [e1, le_div_iff₀ (by positivity)]
      refine mul_le_mul (mul_le_mul (hD i hi _ hg) ?_ (by positivity) (by positivity)) (by gcongr) (by positivity) (by positivity)
      exact (pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.opNorm_mul_apply_le ..).trans ((le_ht _).trans q)) i).trans
        (pow_le_pow_right₀ q1 hi)
    · have z : lc φ g =ᶠ[𝓝 1] fun _ => 0 := by
        have t1 : Tendsto (fun x : ArchimedeanGL₃ K m => g.1 * x) (𝓝 1) (𝓝 g.1) := by
          simpa using (continuous_const_mul g.1).tendsto 1
        have t2 := t1.eventually (notMem_tsupport_iff_eventuallyEq.1 hg)
        have o : IsOpenEmbedding (rI : ArchimedeanGL₃ K m → ArchimedeanMatrixAlgebra₂ K m) := ⟨isEmbedding_rI, isOpen_range_rI⟩
        rw [← map_one (rI (K := K) (n := m)), ← o.map_nhds_eq]
        exact t2.mono fun x hx => (localChart_matrixRealisation φ g x).trans hx
      rw [(z.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero]
      simp only [Pi.zero_apply, norm_zero]; positivity
  refine ⟨continuous_const.mul (c.comp (continuous_snd.mul (continuous_fst.prodMk continuous_const))),
    fun z => smoothFunction_const_mul (smoothFunction_rightTranslate sm (z, 1)) 1, fun r k => ?_⟩
  obtain ⟨B, hB⟩ := ws r k
  refine ⟨B, 2 * k + r, fun z => ?_⟩
  simp only [one_mul]
  exact WS_mul_right_of_WS sm hB z le_rfl
theorem kerT : KirillovOperatorKernel := by
  intro K _ _ n b ν hν
  obtain ⟨F, F1, H⟩ := kernelReductionStep_of_lt (ν := ν) b n (Nat.lt_succ_self n)
  refine ⟨fun h => F (ιinv K n h), by simp only [map_one, F1], fun a t => ?_⟩
  obtain ⟨f, hf, e⟩ := H _ (kf0 t)
  have c : Continuous (Function.uncurry fun g x => f g (x⁻¹, 1)) :=
    c2 hf.cont continuous_fst (continuous_snd.inv.prodMk continuous_const)
  refine ⟨fun g x => f g (x⁻¹, 1), c.measurable, fun r => ?_, fun w hc hp hn g h => ?_⟩
  · obtain ⟨s, hs⟩ := htInt K _ ν hν
    obtain ⟨C, N, hC⟩ := hf.bd (r + s) 0
    have bd : ∀ g x, ‖‖f g (x⁻¹, 1)‖ * ht x ^ r‖ ≤ C * ht g ^ N * (ht x ^ s)⁻¹ := fun g x => by
      have := ht_pos x
      rw [Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_right (hC g (x⁻¹, 1)).norm (by positivity)).trans_eq ?_
      simp only [ht_inv]
      field_simp; ring
    refine ⟨C * ∫ x, (ht x ^ s)⁻¹ ∂ν, N, fun g => ⟨(hs.const_mul _).mono'
      ((c.uncurry_left g).norm.mul (ht_cont.pow r)).aestronglyMeasurable (.of_forall (bd g)), ?_⟩⟩
    refine (le_abs_self _).trans ((norm_integral_le_of_norm_le (hs.const_mul _) (.of_forall (bd g))).trans_eq ?_)
    rw [integral_const_mul]; ring
  · have := e g w hc hp hn (ιinv K n h)
    rw [← archimedeanEmbedding_archimedeanInclusion, ιK_inv, RR_const_mul_comp_mul_right (fun g => a (rI g.1⁻¹)) 1 g 1] at this
    simpa [RR, RightConvolution₃] using this
end ArchimedeanWhittakerTheory.Ker
end
end
