import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegral.ChangeOfVariables
set_option autoImplicit false
open ArtinGalois.EllipticWhittakerLocal Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SplitLocalKernelBlocks
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def SplitOrbitalIntegrand₂ {G : Glob F k} (Q : QS G) (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (b : ((QL.InertMiddleCoordinates n r → Q.x.K) × (QL.OffBlockIndex n r → Q.x.K)) × (QL.OffBlockIndex n r → Q.x.K)) : ℂ :=
  Φ ((upperLeftBlockEmbed n a₁ * Q.splitLocalYElement n r b.1.1 b.1.2)⁻¹ * blockSwapMatrix n r * (upperLeftBlockEmbed n a₂ * Q.splitLocalYElement n r 0 b.2)) *
    (starRingEnd ℂ) (Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r b.1.1 b.1.2)) * Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r 0 b.2)

theorem splitOrbitalIntegral_eq_integral {G : Glob F k} (Q : QS G) (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Q.x.G r) :
    Q.SplitSliceIntegral n r Φ a₁ a₂ = ((‖a₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ (((n : ℂ) - r - 1) / 2) *
      ∫ b, SplitOrbitalIntegrand₂ Q n r Φ a₁.val a₂.val b
        ∂(((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Measure.pi fun _ => Q.D.dx)).prod (Measure.pi fun _ => Q.D.dx)) := rfl

theorem det_norm_one_of_int {K : Type} [NormedField K] [IsUltrametricDist K] {r : ℕ} (p : GL (Fin r) K)
    (hp : ∀ i j, ‖p.val i j‖ ≤ 1) (hp' : ∀ i j, ‖(p⁻¹).val i j‖ ≤ 1) : ‖p.val.det‖ = 1 := by
  have h1 := ultrametric_norm_det_le_one _ hp
  have h2 := ultrametric_norm_det_le_one _ hp'
  have h3 : ‖p.val.det‖ * ‖(p⁻¹).val.det‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, norm_one]
  nlinarith [norm_nonneg p.val.det, norm_nonneg (p⁻¹).val.det]

theorem HH_mul_right_eq_of_character_dlt_eq_one {G : Glob F k} (Q : QS G) (n r : ℕ) (hr : 2 * r < n) (hr1 : 1 ≤ r)
    (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ p₁ p₂ : Q.x.G r)
    (hp₁ : ∀ i j, ‖p₁.val i j‖ ≤ 1) (hp₁' : ∀ i j, ‖(p₁⁻¹).val i j‖ ≤ 1)
    (hp₂ : ∀ i j, ‖p₂.val i j‖ ≤ 1) (hp₂' : ∀ i j, ‖(p₂⁻¹).val i j‖ ≤ 1)
    (hΦ : ∀ s, Φ ((upperLeftBlockEmbed n p₁.val)⁻¹ * s * upperLeftBlockEmbed n p₂.val) = Φ s)
    (hψ : ∀ bM bF bF', Φ ((upperLeftBlockEmbed n a₁.val * Q.splitLocalYElement n r bM (ConjugatedCoordinates n r p₁.val bF))⁻¹ * blockSwapMatrix n r *
        (upperLeftBlockEmbed n a₂.val * Q.splitLocalYElement n r 0 (ConjugatedCoordinates n r p₂.val bF'))) ≠ 0 →
        (Q.D.ψ (dlt Q n r hr hr1 p₁.val bF) : ℂ) = 1 ∧ (Q.D.ψ (dlt Q n r hr hr1 p₂.val bF') : ℂ) = 1) :
    Q.SplitSliceIntegral n r Φ (a₁ * p₁) (a₂ * p₂) = Q.SplitSliceIntegral n r Φ a₁ a₂ := by
  haveI := SymplecticTransfer.fvProper Q.x.v
  haveI : BorelSpace Q.x.K := ⟨rfl⟩
  haveI : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  haveI : SigmaFinite Q.splitQuotientMeasure := by
    have e : Q.splitQuotientMeasure = (Real.toNNReal (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ)))) • Q.D.dx := by
      unfold QS.splitQuotientMeasure; rw [ENNReal.smul_def]; rfl
    rw [e]; infer_instance
  rw [splitOrbitalIntegral_eq_integral, splitOrbitalIntegral_eq_integral]
  have hd : ‖(a₁ * p₁).val.det‖ * ‖(a₂ * p₂).val.det‖ = ‖a₁.val.det‖ * ‖a₂.val.det‖ := by
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul,
      det_norm_one_of_int p₁ hp₁ hp₁', det_norm_one_of_int p₂ hp₂ hp₂', mul_one, mul_one]
  rw [hd]
  congr 1
  let T₁ := (BlockActionLinearEquiv n r p₁).toContinuousLinearEquiv
  let T₂ := (BlockActionLinearEquiv n r p₂).toContinuousLinearEquiv
  let Tm : ((QL.InertMiddleCoordinates n r → Q.x.K) × (QL.OffBlockIndex n r → Q.x.K)) × (QL.OffBlockIndex n r → Q.x.K) →
      ((QL.InertMiddleCoordinates n r → Q.x.K) × (QL.OffBlockIndex n r → Q.x.K)) × (QL.OffBlockIndex n r → Q.x.K) :=
    fun b => ((b.1.1, ConjugatedCoordinates n r p₁.val b.1.2), ConjugatedCoordinates n r p₂.val b.2)
  have hmp : MeasurePreserving Tm
      (((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Measure.pi fun _ => Q.D.dx)).prod (Measure.pi fun _ => Q.D.dx))
      (((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Measure.pi fun _ => Q.D.dx)).prod (Measure.pi fun _ => Q.D.dx)) :=
    ((MeasurePreserving.id _).prod (measurePreserving_TF Q.x Q.D n r p₁ hp₁ hp₁')).prod (measurePreserving_TF Q.x Q.D n r p₂ hp₂ hp₂')
  have hemb : MeasurableEmbedding Tm :=
    (MeasurableEmbedding.id.prodMap T₁.toHomeomorph.measurableEmbedding).prodMap T₂.toHomeomorph.measurableEmbedding
  rw [← hmp.integral_comp hemb (SplitOrbitalIntegrand₂ Q n r Φ a₁.val a₂.val)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  simp only [SplitOrbitalIntegrand₂, Tm]
  rw [Units.val_mul, Units.val_mul, g_transform Q n r hr, hΦ]
  rw [psi_transform Q n r hr hr1 p₁.val, psi_transform Q n r hr hr1 p₂.val]
  by_cases hz : Φ ((upperLeftBlockEmbed n a₁.val * Q.splitLocalYElement n r b.1.1 (ConjugatedCoordinates n r p₁.val b.1.2))⁻¹ * blockSwapMatrix n r *
        (upperLeftBlockEmbed n a₂.val * Q.splitLocalYElement n r 0 (ConjugatedCoordinates n r p₂.val b.2))) = 0
  · rw [hz]; simp
  · obtain ⟨h1, h2⟩ := hψ b.1.1 b.1.2 b.2 hz
    simp only [h1, h2, mul_one]
end ArtinGaloisProofs.SplitLocalKernelBlocks
