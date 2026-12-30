import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsLemma.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.SmoothedCuspForms.NonvanishingPairing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.CuspidalPairingNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.CentralAverage (logNormDet_unipotent_mul₂ logNormDet_rat_mul logNorm_one₂)

theorem twistedEigenformNonvanishingPairing_of_selfAdjoint : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → St_ht → St_ht2 → CuspidalEigenformCompleteness₂ → KernelsHeckeCharacters.St_ker → KernelsHeckeCharacters.St_nz → KernelsHeckeCharacters.KernelConvolutionProperties → SmoothedCuspidalRapidDecay → St_iota →
    St_per → BandConvolutionSelfAdjoint → SmoothedEigenformTwists → BandVolumeFinite → RapidDecayStability → TwistedEigenformNonvanishingPairing := by
  intro hb hw ht ht2 hspec hker hnz hcv1 hgd hiota hper hadj hvv hband _ k _ _ _ m r z w c D hm hw0 hz hD hCu hne hcD
  have ho := hb.om k m
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hne; funext g
    have := hcD ((blockScalarDiagonal m z)⁻¹ * g)
    rw [mul_inv_cancel_left, zero_mul] at this; exact this
  set D' : G k m → ℂ := D ∘ transposeInverse₃ with hD'
  have hD'mg : HasModerateGrowthOfOrder r D' := hasModerateGrowthOfOrder_comp_tinv hb ht hD
  have hD'cu : IsCuspidalFunction₂ D' := hiota k m D hD.1 hCu
  have hD'z : ∀ g, D' (blockScalarDiagonal m z * g) = c⁻¹ * D' g := by
    intro g
    have h1 : transposeInverse₃ (blockScalarDiagonal m z * g) = (blockScalarDiagonal m z)⁻¹ * transposeInverse₃ g := by rw [((hw (Ad k) m).1 _ _).1, tinv_dia_eq_inv]
    have h2 := hcD ((blockScalarDiagonal m z)⁻¹ * transposeInverse₃ g)
    rw [mul_inv_cancel_left] at h2
    simp only [hD', Function.comp, h1]
    rw [h2, inv_mul_cancel_left₀ hc0]
  obtain ⟨g0, hg0⟩ : ∃ g, D' g ≠ 0 := by
    by_contra hcon
    apply hne; funext g
    have := not_not.1 (not_exists.1 hcon (transposeInverse₃ g))
    simpa [hD', ((hw (Ad k) m).1 g g).2.1] using this
  obtain ⟨U, hU, hUn⟩ := hnz k m D' g0 hD'mg.1 hg0
  obtain ⟨M, α, hM, hα, hsupp⟩ := hker k m U hU
  have h3 := hUn M α hα hsupp
  set E1 := cv α D' with hE1
  set E := cv α E1 with hE
  have hE1modGrowth : HasModerateGrowthOfOrder r E1 := (hgd k m r M α D' hm hα hD'mg).1
  have hE1rapidDecay : IsRapidlyDecreasingOnBands E1 := (hgd k m r M α D' hm hα hD'mg).2 hD'cu
  have hE1cuspidal : IsCuspidalFunction₂ E1 := (hcv1 k m M α D' hα hD'mg.1).2.2.1 hD'cu
  have hEmg : HasModerateGrowthOfOrder r E := (hgd k m r M α E1 hm hα hE1modGrowth).1
  have hErd : IsRapidlyDecreasingOnBands E := (hgd k m r M α E1 hm hα hE1modGrowth).2 hE1cuspidal
  have hEcu : IsCuspidalFunction₂ E := (hcv1 k m M α E1 hα hE1modGrowth.1).2.2.1 hE1cuspidal
  have hE1z : ∀ g, E1 (blockScalarDiagonal m z * g) = c⁻¹ * E1 g := cv_mul_left_eq_mul_cv _ _ _ _ hD'z
  have hEz : ∀ g, E (blockScalarDiagonal m z * g) = c⁻¹ * E g := cv_mul_left_eq_mul_cv _ _ _ _ hE1z
  have hEne : E ≠ 0 := by
    intro h0; apply h3; rw [h0]; simp [cv]
  obtain ⟨φ, hφ, a, b, hP, hI⟩ : ∃ φ hφ, ∃ a b : ℝ, Eigen ⟨m, hm, φ, hφ⟩ ∧
      ∫ g in {g | lnd g ∈ Set.Icc a b}, E g * φ g ∂qm k m m ≠ 0 := by
    by_contra hcon
    refine hEne (hspec k m hm E hEmg.1 hEcu (fun a b => integrableOn_band_of_bounded hb hband hm hEmg.1 a b (exists_bound_on_band_of_isRapidlyDecreasingOnBands hErd a b))
      (fun φ hφ a b hP => ?_))
    by_contra hI
    exact hcon ⟨φ, hφ, a, b, hP, hI⟩
  obtain ⟨cφ, hcφ⟩ := hφ.cen z
  have hcφ0 : cφ ≠ 0 := by
    rintro rfl
    apply hφ.ne; funext g
    have := hcφ ((blockScalarDiagonal m z)⁻¹ * g)
    rwa [mul_inv_cancel_left, zero_mul] at this
  have hφcu : IsCuspidalFunction₂ φ := (hb.cusp k m φ).1 hφ
  set F : G k m → ℂ := fun g => E g * φ g with hF
  have hFc : Continuous F := hEmg.1.mul hφ.cont
  have hFq : IsInvariantRationalUnipotentFromRow m F := fun γ g hγ => by simp only [hF, hEcu.1 γ g hγ, hφcu.1 γ g hγ]
  have hFz : ∀ g, F (blockScalarDiagonal m z * g) = (c⁻¹ * cφ) * F g := fun g => by
    simp only [hF, hEz, hcφ]; ring
  have hFint : ∀ a b, IntegrableOn F {g | lnd g ∈ Set.Icc a b} (qm k m m) := by
    intro a b
    obtain ⟨C1, h1⟩ := exists_bound_on_band_of_isRapidlyDecreasingOnBands hErd a b
    obtain ⟨C2, h2⟩ := hφ.bdd
    refine integrableOn_band_of_bounded hb hband hm hFc a b ⟨C1 * C2, fun g hg => ?_⟩
    rw [hF, norm_mul]
    exact mul_le_mul (h1 g hg) (h2 g) (norm_nonneg _) ((norm_nonneg _).trans (h1 g hg))
  have hFsh : ∀ a b, ∫ x in {x | lnd x ∈ Set.Ico (a + w) (b + w)}, F x ∂qm k m m =
      (c * cφ⁻¹) * ∫ x in {x | lnd x ∈ Set.Ico a b}, F x ∂qm k m m := by
    intro a b
    rw [shift hb F hFc.measurable hFq z w _ hz hFz a b, ← mul_assoc]
    have : c * cφ⁻¹ * (c⁻¹ * cφ) = 1 := by field_simp
    rw [this, one_mul]
  obtain ⟨y, hy1, hy2⟩ : ∃ y : ℂ, exp (y * w) = c * cφ⁻¹ ∧
      ∫ x in {x | lnd x ∈ Set.Ico 0 w}, F x * exp (-y * lnd x) ∂qm k m m ≠ 0 := by
    by_contra hcon
    refine hI (hper (G k m) (qm k m m) lnd F w (c * cφ⁻¹) ho.lnd.1.measurable hw0
      (mul_ne_zero hc0 (inv_ne_zero hcφ0)) hFint hFsh (fun y hy => ?_) a b)
    by_contra hI'
    exact hcon ⟨y, hy, hI'⟩
  set y' : ℂ := -y with hy'
  set F' : G k m → ℂ := fun x => φ x * exp (y' * lnd x) with hF'
  obtain ⟨r', hF'mg⟩ := exists_hasModerateGrowthOfOrder_mul_exp_lnd hb ht ht2 hφ.cont hφ.bdd y'
  have hF'cu : IsCuspidalFunction₂ F' := cu_mul_exp_lnd hb hφcu y'
  have hF'z : ∀ g, F' (blockScalarDiagonal m z * g) = c * F' g := by
    intro g
    simp only [hF']
    rw [hcφ, ho.lnd.2.1, hz]
    have : exp (y' * ((-w + lnd g : ℝ) : ℂ)) = exp (y * w) * exp (y' * lnd g) := by
      rw [← Complex.exp_add]; congr 1; rw [hy']; push_cast; ring
    rw [this, hy1]
    field_simp
  set G1 := cv α F' with hG1
  set G2 := cv α G1 with hG2
  have hG1modGrowth : HasModerateGrowthOfOrder r' G1 := (hgd k m r' M α F' hm hα hF'mg).1
  have hG1rapidDecay : IsRapidlyDecreasingOnBands G1 := (hgd k m r' M α F' hm hα hF'mg).2 hF'cu
  have hG1cuspidal : IsCuspidalFunction₂ G1 := (hcv1 k m M α F' hα hF'mg.1).2.2.1 hF'cu
  have hG2modGrowth : HasModerateGrowthOfOrder r' G2 := (hgd k m r' M α G1 hm hα hG1modGrowth).1
  have hG2cuspidal : IsCuspidalFunction₂ G2 := (hcv1 k m M α G1 hα hG1modGrowth.1).2.2.1 hG1cuspidal
  have hG1z : ∀ g, G1 (blockScalarDiagonal m z * g) = c * G1 g := cv_mul_left_eq_mul_cv _ _ _ _ hF'z
  have hG2z : ∀ g, G2 (blockScalarDiagonal m z * g) = c * G2 g := cv_mul_left_eq_mul_cv _ _ _ _ hG1z
  have s1 : ∫ g, G1 g * E1 g ∂mb k m w = ∫ g, F' g * E g ∂mb k m w :=
    hadj k m r' M α z w c c⁻¹ F' E1 hm hα hw0 hz hF'mg hF'cu.1 hE1modGrowth.1 hE1cuspidal.1 hE1rapidDecay (mul_inv_cancel₀ hc0)
      (fun g => ⟨hF'z g, hE1z g⟩)
  have s2 : ∫ g, E1 g * G1 g ∂mb k m w = ∫ g, D' g * G2 g ∂mb k m w :=
    hadj k m r M α z w c⁻¹ c D' G1 hm hα hw0 hz hD'mg hD'cu.1 hG1modGrowth.1 hG1cuspidal.1 hG1rapidDecay (inv_mul_cancel₀ hc0)
      (fun g => ⟨hD'z g, hG1z g⟩)
  have s3 : ∫ g, D' g * G2 g ∂mb k m w ≠ 0 := by
    rw [← s2]
    have e1 : (fun g => E1 g * G1 g) = fun g => G1 g * E1 g := by funext g; ring
    rw [e1, s1]
    have e2 : (fun g => F' g * E g) = fun x => F x * exp (-y * lnd x) := by
      funext g; simp only [hF', hF, hy']; ring
    rw [e2]
    exact hy2
  obtain ⟨S, bb, ω, hω, hV⟩ := hvv k m hm φ hφ M α y' hP hM hα
  have s4 := ((hband k m hm).2 z w (fun g => D' g * G2 g) hw0 hz (hD'mg.1.mul hG2modGrowth.1).measurable
    (fun γ g hγ => by simp only [hD'cu.1 γ g hγ, hG2cuspidal.1 γ g hγ])
    (fun g => by simp only [hD'z, hG2z]; field_simp)).2
  obtain ⟨g1, hg1⟩ : ∃ g, G2 g ≠ 0 := by
    by_contra hcon
    apply s3
    have : (fun g => D' g * G2 g) = fun _ => 0 := by
      funext g; rw [not_not.1 (not_exists.1 hcon g), mul_zero]
    rw [this, integral_zero]
  refine ⟨y'.re, S, bb, ω, _, ⟨hm, hw0, hz, hω, ?_⟩, hV, ?_⟩
  · have h1 := hV.sp.2.1 z g1
    simp only [] at h1
    rw [← hF', ← hG1, ← hG2, hG2z, ho.lnd.2.1, hz] at h1
    have h2 : exp (-(y'.re : ℂ) * ((-w + lnd g1 : ℝ) : ℂ)) = exp (y'.re * w) * exp (-(y'.re : ℂ) * lnd g1) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h2] at h1
    have h3 : G2 g1 * exp (-(y'.re : ℂ) * lnd g1) ≠ 0 := mul_ne_zero hg1 (Complex.exp_ne_zero _)
    apply mul_right_cancel₀ h3
    rw [← h1]
    simp only [Nat.cast_zero, zero_div, add_zero]
    ring
  · rw [← hF', ← hG1, ← hG2]
    rw [← s4] at s3
    convert s3 using 2
    funext g
    simp only [hD', Function.comp, ((hw (Ad k) m).1 g g).2.1, lnd_tinv_eq_neg hb hw]
    have h2 : exp (-(y'.re : ℂ) * lnd g) * exp (-(y'.re : ℂ) * ((-lnd g : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
    calc D g * exp (-(y'.re : ℂ) * lnd g) * (G2 (transposeInverse₃ g) * exp (-(y'.re : ℂ) * ((-lnd g : ℝ) : ℂ)))
        = D g * G2 (transposeInverse₃ g) * (exp (-(y'.re : ℂ) * lnd g) * exp (-(y'.re : ℂ) * ((-lnd g : ℝ) : ℂ))) := by ring
      _ = D g * G2 (transposeInverse₃ g) := by rw [h2, mul_one]

end GeneralLinearForms.GodementJacquet.CuspidalPairingNonvanishing
