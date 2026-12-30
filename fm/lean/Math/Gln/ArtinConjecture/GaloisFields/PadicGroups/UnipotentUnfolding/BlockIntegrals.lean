import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.BlockConjugation
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.RightInvariance
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.z6swap
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem cL_cont : Continuous (cL (x := x) m) := continuous_pi fun p => by
  unfold cL
  generalize eL m p = s
  rcases s with a | a
  · exact (continuous_apply a).comp continuous_fst
  · exact (continuous_apply a).comp continuous_snd

theorem continuous_rightChart : Continuous (cR (x := x) m) := continuous_pi fun p => by
  unfold cR
  generalize eR m p = s
  rcases s with a | a
  · exact (continuous_apply a).comp continuous_fst
  · exact (continuous_apply a).comp continuous_snd

theorem uLg_cont : Continuous (lastColumnUnipotent₃ (x := x) (m := m)) :=
  continuous_unipotentChart.comp (cL_cont.comp (continuous_const.prodMk continuous_id))
theorem continuous_eN : Continuous (eN (x := x) (m := m)) :=
  continuous_unipotentChart.comp (cL_cont.comp (continuous_id.prodMk continuous_const))

theorem chart_L (D : Ms x) (φ : x.G (m + 1) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ b, φ (uM b) ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => D.dx) =
      ∫⁻ b, ∫⁻ v, φ (lastColumnUnipotent₃ v * eN b) ∂(Measure.pi fun _ : Fin m => D.dx) ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri m => D.dx) := by
  have := D.haar
  rw [← (cL_pres D m).lintegral_comp (f := fun b => φ (uM b)) (hφ.comp continuous_unipotentChart.measurable),
    lintegral_prod (fun q => φ (uM (cL m q))) (hφ.comp (continuous_unipotentChart.comp cL_cont).measurable).aemeasurable]
  simp only [uM_cL_eq_lastColumnUnipotent_mul_eN]

theorem chart_R (D : Ms x) (φ : x.G (m + 1) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ b, φ (uM b) ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => D.dx) =
      ∫⁻ b, ∫⁻ v, φ (lowerRightUnipotentBlock b * firstRowUnipotent₂ v) ∂(Measure.pi fun _ : Fin m => D.dx) ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri m => D.dx) := by
  have := D.haar
  rw [← (measurePreserving_cR D m).lintegral_comp (f := fun b => φ (uM b)) (hφ.comp continuous_unipotentChart.measurable),
    lintegral_prod (fun q => φ (uM (cR m q))) (hφ.comp (continuous_unipotentChart.comp continuous_rightChart).measurable).aemeasurable]
  simp only [uM_cR_eq_lowerRightBlock_mul_firstRowUnipotent]

theorem slide (D : Ms x) (φ : x.G (m + 1) → ℝ≥0∞) (hφ : Measurable φ) (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K) :
    ∫⁻ v, φ (lastColumnUnipotent₃ v * eN b) ∂(Measure.pi fun _ : Fin m => D.dx) = ∫⁻ w, φ (eN b * lastColumnUnipotent₃ w) ∂(Measure.pi fun _ : Fin m => D.dx) := by
  simp_rw [eN_mul_lastColumnUnipotent]
  exact ((mv_pres D (uniT_uM b)).lintegral_comp (f := fun v => φ (lastColumnUnipotent₃ v * eN b))
    (hφ.comp (uLg_cont.mul continuous_const).measurable)).symm

def BlockCutOff (D : Ms x) (c : ℝ≥0∞) (g : x.G (m + 1)) : ℝ≥0∞ :=
  c * ∫⁻ v, chi x (m + 1) (lastColumnUnipotent₃ v * g) ∂(Measure.pi fun _ : Fin m => D.dx)

theorem blockCutOff_meas (D : Ms x) (c : ℝ≥0∞) : Measurable (BlockCutOff (m := m) D c) := by
  have := D.haar
  exact (Measurable.lintegral_prod_right' (f := fun p : x.G (m + 1) × (Fin m → x.K) => chi x (m + 1) (lastColumnUnipotent₃ p.2 * p.1))
    (chi_meas.comp ((uLg_cont.measurable.comp measurable_snd).mul measurable_fst))).const_mul c

theorem blockCutOff_one (D : Ms x) {c : ℝ≥0∞}
    (hc : ∀ φ : x.G (m + 1) → ℝ≥0∞, Measurable φ →
      ∫⁻ u, φ u.1 ∂nu x (m + 1) = c * ∫⁻ b, φ (uM b) ∂Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => D.dx)
    (h : x.G (m + 1)) : ∫⁻ b, BlockCutOff D c (eN b * h) ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri m => D.dx) = 1 := by
  have := D.haar
  have hm : Measurable fun b : ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K => ∫⁻ v, chi x (m + 1) (lastColumnUnipotent₃ v * eN b * h) ∂(Measure.pi fun _ : Fin m => D.dx) :=
    Measurable.lintegral_prod_right' (f := fun p : (ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K) × (Fin m → x.K) => chi x (m + 1) (lastColumnUnipotent₃ p.2 * eN p.1 * h))
      (chi_meas.comp (((uLg_cont.measurable.comp measurable_snd).mul (continuous_eN.measurable.comp measurable_fst)).mul_const h))
  calc ∫⁻ b, BlockCutOff D c (eN b * h) ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri m => D.dx)
      = c * ∫⁻ b, ∫⁻ v, chi x (m + 1) (lastColumnUnipotent₃ v * eN b * h) ∂(Measure.pi fun _ : Fin m => D.dx) ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri m => D.dx) := by
        rw [← lintegral_const_mul _ hm]; simp only [BlockCutOff, mul_assoc]
    _ = c * ∫⁻ b, chi x (m + 1) (uM b * h) ∂Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => D.dx := by
        rw [chart_L D (fun u => chi x (m + 1) (u * h)) (chi_meas.comp (measurable_mul_const h))]
    _ = ∫⁻ u, chi x (m + 1) (u.1 * h) ∂nu x (m + 1) := (hc _ (chi_meas.comp (measurable_mul_const h))).symm
    _ = 1 := chi_int h

end ArtinGaloisProofs.z6swap
