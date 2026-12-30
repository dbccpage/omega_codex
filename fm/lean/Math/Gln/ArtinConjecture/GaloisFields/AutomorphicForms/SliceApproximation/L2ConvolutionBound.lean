import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceApproximation.Convolution
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.Unitriangular
set_option autoImplicit false
set_option linter.unusedSectionVars false
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities MeasureTheory
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.SlicePoincareMembership
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

instance borel_aux : BorelSpace (AdelicUpperUnipotent k r) := ⟨rfl⟩

instance cntGQ : Countable (RationalGeneralLinear k r) := by
  have : Countable (Matrix (Fin r) (Fin r) k) := inferInstanceAs (Countable (Fin r → Fin r → k))
  have : Countable (GL (Fin r) k) := Function.Injective.countable Units.val_injective
  have h : ((RationalGeneralLinear k r : Subgroup (RamanujanSelberg.G k r)) : Set (RamanujanSelberg.G k r)).Countable :=
    (Set.countable_range (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)))).mono fun x hx => MonoidHom.mem_range.1 hx
  exact h.to_subtype

theorem nu_fin (Z : Fix k r) : IsFiniteMeasure (Z.μU.restrict Z.DU) :=
  ⟨by rw [Measure.restrict_apply_univ, Z.one]; exact ENNReal.one_lt_top⟩

def AbsolutePeriodIntegral (Z : Fix k r) (A : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) : ℝ≥0∞ :=
  ∫⁻ u in Z.DU, ∑' a : RationalGeneralLinear k r, ‖A (u.1⁻¹ * a.1 * g)‖ₑ ∂Z.μU

set_option synthInstance.maxHeartbeats 200000 in
theorem term_meas (A : RamanujanSelberg.G k r → ℂ) (hA : Continuous A) :
    Measurable fun p : AdelicUpperUnipotent k r × RamanujanSelberg.G k r => ∑' a : RationalGeneralLinear k r, ‖A (p.1.1⁻¹ * a.1 * p.2)‖ₑ := by
  have e1 : OpensMeasurableSpace (AdelicUpperUnipotent k r) := @BorelSpace.opensMeasurable _ _ _ borel_aux
  have e2 : OpensMeasurableSpace (RamanujanSelberg.G k r) := @BorelSpace.opensMeasurable _ _ _ borel₂
  have e3 : SecondCountableTopologyEither (AdelicUpperUnipotent k r) (RamanujanSelberg.G k r) := ⟨Or.inr ArtinGaloisProofs.a12_unimod.scG⟩
  have e4 : OpensMeasurableSpace (AdelicUpperUnipotent k r × RamanujanSelberg.G k r) := Prod.opensMeasurableSpace
  refine Measurable.ennreal_tsum fun a => ?_
  refine (hA.comp ?_).enorm.measurable
  exact ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_const).mul continuous_snd

set_option synthInstance.maxHeartbeats 200000 in
theorem measurable_Qa_of_continuous (Z : Fix k r) (A : RamanujanSelberg.G k r → ℂ) (hA : Continuous A) : Measurable (AbsolutePeriodIntegral Z A) := by
  have := nu_fin Z
  have : SFinite (Z.μU.restrict Z.DU) := inferInstance
  exact (term_meas A hA).lintegral_prod_left'

theorem Qa_rational_mul (Z : Fix k r) (A : RamanujanSelberg.G k r → ℂ) (γ : RationalGeneralLinear k r) (g : RamanujanSelberg.G k r) : AbsolutePeriodIntegral Z A (γ.1 * g) = AbsolutePeriodIntegral Z A g := by
  unfold AbsolutePeriodIntegral
  congr 1; funext u
  rw [← (Equiv.mulRight γ).tsum_eq (fun a : RationalGeneralLinear k r => ‖A (u.1⁻¹ * a.1 * g)‖ₑ)]
  congr 1; funext a
  simp [mul_assoc]


theorem shiftD (Z : Fix k r) [Z.μ.IsMulRightInvariant] (F : RamanujanSelberg.G k r → ℝ≥0∞)
    (hinv : ∀ (γ : RationalGeneralLinear k r) x, F (γ.1 * x) = F x) (c : RamanujanSelberg.G k r) :
    ∫⁻ g in Z.D, F (g * c) ∂Z.μ = ∫⁻ g in Z.D, F g ∂Z.μ := by
  have := Z.h
  have : SMulInvariantMeasure (RationalGeneralLinear k r) (RamanujanSelberg.G k r) Z.μ :=
    ⟨fun γ s _ => by simpa [Subgroup.smul_def] using measure_preimage_mul Z.μ γ.1 s⟩
  set s := (fun x => x * c⁻¹) ⁻¹' Z.D with hsdef
  have hs : IsFundamentalDomain (RationalGeneralLinear k r) s Z.μ :=
    Z.fd.preimage_of_equiv (f := fun x => x * c⁻¹) (measurePreserving_mul_right Z.μ c⁻¹).quasiMeasurePreserving
      (e := id) Function.bijective_id (fun γ x => by simp [Subgroup.smul_def, mul_assoc])
  have e1 : Z.D = (fun x => x * c) ⁻¹' s := by ext x; simp [hsdef]
  calc ∫⁻ g in Z.D, F (g * c) ∂Z.μ = ∫⁻ g in (fun x => x * c) ⁻¹' s, F (g * c) ∂Z.μ := by rw [← e1]
    _ = ∫⁻ g in s, F g ∂Z.μ :=
      (measurePreserving_mul_right Z.μ c).setLIntegral_comp_preimage_emb (MeasurableEquiv.mulRight c).measurableEmbedding F s
    _ = ∫⁻ g in Z.D, F g ∂Z.μ := hs.setLIntegral_eq Z.fd F (fun γ x => hinv γ x)

theorem cs {α : Type} [MeasurableSpace α] (m : Measure α) (w F : α → ℝ≥0∞) (hw : AEMeasurable w m)
    (hF : AEMeasurable F m) : (∫⁻ y, w y * F y ∂m) ^ 2 ≤ (∫⁻ y, w y ∂m) * ∫⁻ y, w y * F y ^ 2 ∂m := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq m Real.HolderConjugate.two_two (f := fun y => w y ^ (1 / 2 : ℝ))
    (g := fun y => w y ^ (1 / 2 : ℝ) * F y) (hw.pow_const _) ((hw.pow_const _).mul hF)
  have e1 : ∀ y, w y ^ (1 / 2 : ℝ) * (w y ^ (1 / 2 : ℝ) * F y) = w y * F y := by
    intro y
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e2 : ∀ y, (w y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = w y := by
    intro y; rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∀ y, (w y ^ (1 / 2 : ℝ) * F y) ^ (2 : ℝ) = w y * F y ^ 2 := by
    intro y; rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2, ENNReal.rpow_two]
  simp only [Pi.mul_apply, e1, e2, e3] at h
  have h2 := pow_le_pow_left₀ bot_le h 2
  refine le_trans h2 (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast ((∫⁻ a, w a * F a ^ 2 ∂m) ^ (1 / 2 : ℝ)),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

set_option synthInstance.maxHeartbeats 200000 in
theorem l2_conv (Z : Fix k r) [Z.μ.IsMulRightInvariant] (A : RamanujanSelberg.G k r → ℂ) (hA : Continuous A)
    (w : RamanujanSelberg.G k r → ℝ≥0∞) (hw : AEMeasurable w Z.μ) :
    ∫⁻ g in Z.D, (∫⁻ y, w y * AbsolutePeriodIntegral Z A (g * y⁻¹) ∂Z.μ) ^ 2 ∂Z.μ ≤
      (∫⁻ y, w y ∂Z.μ) ^ 2 * ∫⁻ g in Z.D, AbsolutePeriodIntegral Z A g ^ 2 ∂Z.μ := by
  have := Z.h
  have hsf : SFinite Z.μ := inferInstance
  have hQ := measurable_Qa_of_continuous Z A hA
  have hQ2 : Measurable fun p : RamanujanSelberg.G k r × RamanujanSelberg.G k r => AbsolutePeriodIntegral Z A (p.1 * p.2⁻¹) ^ 2 :=
    (hQ.comp (measurable_fst.mul measurable_snd.inv)).pow_const 2
  have hj : AEMeasurable (fun p : RamanujanSelberg.G k r × RamanujanSelberg.G k r => w p.2 * AbsolutePeriodIntegral Z A (p.1 * p.2⁻¹) ^ 2)
      ((Z.μ.restrict Z.D).prod Z.μ) := by
    have hws : AEMeasurable (fun p : RamanujanSelberg.G k r × RamanujanSelberg.G k r => w p.2) ((Z.μ.restrict Z.D).prod Z.μ) := hw.comp_snd
    exact hws.mul hQ2.aemeasurable
  calc ∫⁻ g in Z.D, (∫⁻ y, w y * AbsolutePeriodIntegral Z A (g * y⁻¹) ∂Z.μ) ^ 2 ∂Z.μ
      ≤ ∫⁻ g in Z.D, (∫⁻ y, w y ∂Z.μ) * ∫⁻ y, w y * AbsolutePeriodIntegral Z A (g * y⁻¹) ^ 2 ∂Z.μ ∂Z.μ :=
        lintegral_mono fun g => cs Z.μ w _ hw (hQ.comp (measurable_const.mul measurable_inv)).aemeasurable
    _ = (∫⁻ y, w y ∂Z.μ) * ∫⁻ g in Z.D, ∫⁻ y, w y * AbsolutePeriodIntegral Z A (g * y⁻¹) ^ 2 ∂Z.μ ∂Z.μ :=
        lintegral_const_mul'' _ hj.lintegral_prod_right'
    _ = (∫⁻ y, w y ∂Z.μ) * ∫⁻ y, ∫⁻ g in Z.D, w y * AbsolutePeriodIntegral Z A (g * y⁻¹) ^ 2 ∂Z.μ ∂Z.μ := by
        rw [lintegral_lintegral_swap (f := fun g y => w y * AbsolutePeriodIntegral Z A (g * y⁻¹) ^ 2) hj]
    _ = (∫⁻ y, w y ∂Z.μ) * ∫⁻ y, w y * ∫⁻ g in Z.D, AbsolutePeriodIntegral Z A g ^ 2 ∂Z.μ ∂Z.μ := by
        congr 1; refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul (w y) (f := fun g => AbsolutePeriodIntegral Z A (g * y⁻¹) ^ 2) ((hQ.comp (measurable_mul_const y⁻¹)).pow_const 2)]
        congr 1
        exact shiftD Z (fun g => AbsolutePeriodIntegral Z A g ^ 2) (fun γ x => by rw [Qa_rational_mul]) y⁻¹
    _ = (∫⁻ y, w y ∂Z.μ) ^ 2 * ∫⁻ g in Z.D, AbsolutePeriodIntegral Z A g ^ 2 ∂Z.μ := by
        rw [lintegral_mul_const'' _ hw, sq, mul_assoc]

end ArtinGaloisProofs.SlicePoincareMembership
