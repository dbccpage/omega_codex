import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.HessenbergFourier.IntegralAfterInversion
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix ArtinGalois.LocalZetaUnfolding ArtinGalois.Z ArtinGalois.AutZ
open scoped Classical
noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace SymplecticTransfer.fvMeas
namespace ArtinGaloisProofs.HessenbergFourierIdentity
variable {x : LocalCorrespondence.LF} {n : ℕ}

def Psi (D : LocalCorrespondence.Ms x) (Φ : (Fin n → Fin n → x.K) → ℂ) : (Fin (rN n) → x.K) → (HessenbergIndex n → x.K) → ℂ :=
  fun y h => Φ (MatrixOfParts (y, h)) * (D.ψ (hessenbergTrace h) : ℂ)

theorem continuous_hessenbergTrace : Continuous (hessenbergTrace (x := x) (n := n)) :=
  continuous_finsetSum _ fun _ _ => continuous_apply _

theorem step3 (D : LocalCorrespondence.Ms x) (Φ : (Fin n → Fin n → x.K) → ℂ) (hΦ : Continuous Φ) (z : Fin (rN n) → x.K) :
    UnipotentTraceFourierIntegral D Φ (-(fun s => z ((eN n).symm s))) =
      ∫ p, Psi D Φ p.1 p.2 * (D.ψ (-(∑ i, p.1 i * z i)) : ℂ)
        ∂(ArtinGaloisProofs.WhittakerUnipotentIntegral₂.mu D (Fin (rN n))).prod (Measure.pi fun _ : HessenbergIndex n => D.dx) := by
  have := D.haar
  unfold UnipotentTraceFourierIntegral
  rw [← (matrixOfParts_mp (n := n) D).map_eq, integral_map matrixOfParts_cont.measurable.aemeasurable]
  · refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [Psi]
    rw [trace_matrixOfParts]
    have : ∑ k, (-(fun s => z ((eN n).symm s))) (eN n k) * p.1 k = -(∑ i, p.1 i * z i) := by
      simp [mul_comm, Finset.sum_neg_distrib]
    rw [this, psi_add]; ring
  · exact (hΦ.mul ((psi_cont D).comp (continuous_const.matrix_mul continuous_id).matrix_trace)).aestronglyMeasurable

theorem integral_gjHat_unipotent (x : LocalCorrespondence.LF) (n : ℕ) (D : LocalCorrespondence.Ms x) (φ : Fn x n) (g : x.G n) (hφ : IsSchwartzVanishingIf false φ) :
    ∫ v, godementJacquetFourier D φ (g⁻¹ * (unipotentGL₂ (n := n) v)⁻¹).val * psiN D v ∂Measure.pi (fun _ => D.dx) =
      (‖g.val.det‖ : ℂ) ^ (n : ℂ) * HessenbergTraceIntegral D φ g.val := by
  have := D.haar
  have hφ' : IsLocallyConstant φ ∧ HasCompactSupport φ := hφ.1
  let Φ : (Fin n → Fin n → x.K) → ℂ := fun m => φ (rmul g m)
  have hlc : IsLocallyConstant Φ := hφ'.1.comp_continuous (rmul g).continuous
  have hcs : HasCompactSupport Φ := hφ'.2.comp_homeomorph (rmul g)
  have hc : Continuous Φ := hlc.continuous
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcs
  obtain ⟨R, hR⟩ := (IsCompact.isBounded hcs).subset_closedBall 0
  have hR' : ∀ m, Φ m ≠ 0 → ‖m‖ ≤ R := fun m hm => by
    simpa using hR (subset_tsupport _ hm)
  obtain ⟨δ, hδ, hδu⟩ := unif_lc hlc hcs
  have e1 : ∀ v, godementJacquetFourier D φ (g⁻¹ * (unipotentGL₂ (n := n) v)⁻¹).val * psiN D v =
      ((‖g.val.det‖ ^ n : ℝ) : ℂ) * (UnipotentTraceFourierIntegral D Φ (unipotentInverseCoords v) * (D.ψ (superdiagonalSum₇ v) : ℂ)) := fun v => by
    rw [step1]; simp only [psiN, superdiagonalSum₇]; ring
  simp_rw [e1]
  rw [integral_const_mul, step2]
  simp_rw [step3 D Φ hc]
  have hPsiR : ∀ y h, Psi D Φ y h ≠ 0 → Φ (MatrixOfParts (y, h)) ≠ 0 := fun y h hne h0 => hne (by simp [Psi, h0])
  rw [par_inv D (Measure.pi fun _ : HessenbergIndex n => D.dx) (Psi D Φ)
    (fun h => (hlc.comp_continuous (matrixOfParts_cont.comp (continuous_id.prodMk continuous_const))).mul
      (IsLocallyConstant.const _))
    (fun h => HasCompactSupport.intro (SymplecticTransfer.vec_ball_compact (F := x.F) (v := x.v) (ι := Fin (rN n)) R) fun y hy => by
      by_contra hne
      exact hy ((norm_y_le (y, h)).trans (hR' _ (hPsiR y h hne))))
    ((hc.comp matrixOfParts_cont).mul ((psi_cont D).comp (continuous_hessenbergTrace.comp continuous_snd))).measurable
    ((norm_nonneg _).trans (hC 0))
    (fun y h => by simp only [Psi, norm_mul, psi_norm, mul_one]; exact hC _)
    (fun y h hne => (norm_y_le (y, h)).trans (hR' _ (hPsiR y h hne)))
    (isClosed_le continuous_norm continuous_const).measurableSet
    (SymplecticTransfer.vec_ball_compact (F := x.F) (v := x.v) (ι := HessenbergIndex n) R).measure_lt_top.ne
    (fun y h hne => show ‖h‖ ≤ R from (norm_h_le (y, h)).trans (hR' _ (hPsiR y h hne)))
    hδ
    (fun y y0 h hy0 => by
      simp only [Psi]
      rw [hδu _ _ (lt_of_le_of_lt (norm_matrixOfParts_sub y y0 h) hy0)])]
  rw [Complex.cpow_natCast, ← Complex.ofReal_pow]
  congr 1
  unfold HessenbergTraceIntegral
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  simp only [Psi, Φ, matrixOfParts_hess, trace_hess]
  congr 1

end ArtinGaloisProofs.HessenbergFourierIdentity

theorem ArtinGalois.LocalZetaUnfolding.hessenbergFourier_holds : ArtinGalois.LocalZetaUnfolding.Hes := by
  unfold ArtinGalois.LocalZetaUnfolding.Hes
  intro x n D φ g hφ
  exact ArtinGaloisProofs.HessenbergFourierIdentity.integral_gjHat_unipotent x n D φ g hφ
