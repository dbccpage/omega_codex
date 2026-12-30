import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.Derivatives
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.CapelliEigenfunctions

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanCapelliKernels
open GeneralLinearForms.RankinSelbergDefinitions hiding IsSmoothVector₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.FirstRowExpansion GeneralLinearForms.Proofs₂.RealCapelliEigenvalues GeneralLinearForms.Proofs₂.ArchimedeanBounds_res GeneralLinearForms.Proofs₂.CapelliProducts GeneralLinearForms.Proofs₂.ArchimedeanHaarMeasure GeneralLinearForms.Proofs₂.ArchimedeanBounds_der

variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

theorem exp_mul_logDet_eq_character (s : ℂ) (x : GL (Fin n) 𝕜) : exp (s * ld x) = ch (0, s) (dt x) := by
  simp only [ArchimedeanWhittaker.ch, zpow_zero, one_mul]; rfl

theorem ld_inv_eq_neg (x : GL (Fin n) 𝕜) : ld x⁻¹ = -ld x := by
  have : (x⁻¹).val.det = x.val.det⁻¹ := by
    have e : (x⁻¹).val.det = (dt x⁻¹).val := rfl
    rw [e, dt, map_inv, Units.val_inv_eq_inv_val]; rfl
  rw [ld, ld, this, ← Real.log_inv, md, md, norm_inv, inv_pow]

theorem eig (hA : ArchimedeanModels.TwistedCapelliIdentityOnGroup) (hc : ArchimedeanModels.DetCharacterShiftsDiagonalOperators) (hR : ArchimedeanModels.CapelliOperatorRowDeterminant) {w : GL (Fin n) 𝕜 → ℂ} {l : Multiset ℂ} (hw : InfAt (J 𝕜 n) w l) (s a : ℂ) (g : GL (Fin n) 𝕜) :
    capelli (J 𝕜 n) a (fun y => ch (0, -s) (dt y) * w y⁻¹) g = (l.map fun z => a - z - s).prod * (ch (0, -s) (dt g) * w g⁻¹) := by
  rw [cap_tw hc _ (smooth_comp_inv₂ hw.2.1), cap_inv hA hc hR hw.2.1, hw.2.2, mul_left_comm (Multiset.prod _), ← mul_assoc ((-1) ^ n)]
  congr 2
  have e3 := Multiset.prod_map_neg (l.map fun z => -(a + rA 𝕜 (0, -s)) + z)
  rw [Multiset.card_map, hw.1, Multiset.map_map] at e3
  rw [← e3]
  exact congrArg _ (Multiset.map_congr rfl fun z _ => by simp [rA]; ring)

theorem cc_lin {α α' : GL (Fin n) 𝕜 → ℂ} (h : IsContinuousCompactSupport₅ α) (h' : IsContinuousCompactSupport₅ α') (c : ℂ) : IsContinuousCompactSupport₅ fun x => α' x - c * α x :=
  ⟨h'.1.sub (continuous_const.mul h.1), h'.2.sub (h.2.mul_left (f := fun _ => c))⟩

theorem int_lin {ν : Measure (GL (Fin n) 𝕜)} (hν : IsBiInvariantHaarMeasure ν) {α α' f : GL (Fin n) 𝕜 → ℂ} (h : IsContinuousCompactSupport₅ α) (h' : IsContinuousCompactSupport₅ α') (hf : Continuous f) (c : ℂ) :
    ∫ x, (α' x - c * α x) * f x ∂ν = ∫ x, α' x * f x ∂ν - c * ∫ x, α x * f x ∂ν := by
  have := borel₂ (𝕜 := 𝕜) (n := n)
  have := hν.1
  have i1 : Integrable (fun x => α' x * f x) ν := (h'.1.mul hf).integrable_of_hasCompactSupport h'.2.mul_right
  have i2 : Integrable (fun x => α x * f x) ν := (h.1.mul hf).integrable_of_hasCompactSupport h.2.mul_right
  rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul c)]
  congr 1; funext x; ring

theorem main : ArchimedeanRankinSelberg.LieDerivativeUnderIntegral → ArchimedeanModels.CapelliCommutesWithRightTranslation → ArchimedeanModels.TwistedCapelliIdentityOnGroup → ArchimedeanModels.CapelliOperatorRowDeterminant → ArchimedeanModels.DetCharacterShiftsDiagonalOperators → ArchimedeanBounds.TestFunctionConvolutionTransfer := by
  intro hd hK hA hR hc 𝕜 _ n ν α u hν hα
  have := borel₂ (𝕜 := 𝕜) (n := n)
  have := hν.2.2
  have hT := dop_caps_list (𝕜 := 𝕜) (n := n) u
  have h' := tst_ck_of_tst (hT.testElement (tst_ck_of_tst hα))
  have h4 : ∀ w, Continuous w → caps u (AdaptedFunctions.cj ν (J 𝕜 n) α w) = AdaptedFunctions.cj ν (J 𝕜 n) (ck (caps u (ck α))) w := fun w hw => by
    simpa only [ck_ck_eq_self] using (smooth_convolution_and_operator_comm hd hν (tst_ck_of_tst hα) hw).2 _ hT
  have h3 : ∀ f, Sm f → AdaptedFunctions.cj ν (J 𝕜 n) (ck (caps u (ck α))) f = AdaptedFunctions.cj ν (J 𝕜 n) α (caps u f) := fun f hf => by
    funext g
    rw [← h4 f (continuous_of_smoothGL hf), operator_convolution_eq_integral hd hν hα.1 hf hT]
    simp only [capelliProduct_rightTranslate hK u hf]; rfl
  refine ⟨_, h', ⟨hα.1, h'.1, fun l s => ⟨?_, fun w hw => ?_⟩⟩, h3, h4⟩
  · have := compactSupportClass_transform (cc_lin hα.1 h'.1 (u.map fun a => (l.map fun z => a - z - s).prod).prod)
    simp only [exp_mul_logDet_eq_character]
    exact ⟨this.1.mul (continuous_of_smoothGL (hc 𝕜 n _).1), this.2.mul_right⟩
  · have hf : MatrixDerivatives.Sm fun y => ArchimedeanWhittaker.ch (0, -s) (dt y) * w y⁻¹ := smooth_mul₂ (hc 𝕜 n _).1 (smooth_comp_inv₂ hw.2.1)
    have a1 := congrFun (h3 _ hf) 1
    rw [caps_eig hf _ (eig hA hc hR hw s)] at a1
    simp only [AdaptedFunctions.cj, one_mul, MonoidHom.id_apply, mul_left_comm (α _), integral_const_mul] at a1
    rw [← integral_inv_eq_self]
    simp only [inv_inv, ld_inv_eq_neg, ofReal_neg, mul_neg, ← neg_mul, exp_mul_logDet_eq_character, mul_assoc]
    rw [int_lin hν hα.1 h'.1 (continuous_of_smoothGL hf), a1]
    simp only [mul_left_comm (α _), sub_self]

end GeneralLinearForms.Proofs₂.ArchimedeanCapelliKernels
