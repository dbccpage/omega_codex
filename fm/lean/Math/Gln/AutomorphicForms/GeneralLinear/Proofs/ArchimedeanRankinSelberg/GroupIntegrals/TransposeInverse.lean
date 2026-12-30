import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.GroupIntegrals.InversionJacobian

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GroupIntegralTransposeInverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {r : ℕ}

theorem transposeInv_torusDiag (T : Fin r → ℝˣ) : transposeInverse₃ (dg T) = dg T⁻¹ := by
  apply Units.ext
  show (diagonal fun i => ((T i)⁻¹ : ℝˣ).val)ᵀ = diagonal fun i => ((T⁻¹ : Fin r → ℝˣ) i).val
  rw [diagonal_transpose]; rfl

theorem tinv_eq_self_of_uk (o : GL (Fin r) ℝ) (ho : IsUnitaryGL o) : transposeInverse₃ o = o := by
  have h : o.val * o.valᵀ = 1 := by
    have := ho
    unfold IsUnitaryGL at this
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have h2 : (o⁻¹ : GL (Fin r) ℝ).val = o.valᵀ := Units.inv_eq_of_mul_eq_one_right h
  apply Units.ext
  show (o⁻¹ : GL (Fin r) ℝ).valᵀ = o.val
  rw [h2, transpose_transpose]

theorem pt (F : GL (Fin r) ℝ → ℂ) (o : GL (Fin r) ℝ) (ho : IsUnitaryGL o) (t : Fin r → ℝ) :
    inI (fun x => F (wl r * transposeInverse₃ x)) o t = (InversionJacobian t : ℂ) * inI F (wl r * o) (ph t) := by
  by_cases h : ∀ i, t i ≠ 0
  · have h' : ∀ i, ph t i ≠ 0 := fun i => inv_ne_zero (h _)
    unfold inI
    rw [dif_pos h, dif_pos h', scal t h]
    have e : wl r * transposeInverse₃ (dg (fun i => Units.mk0 _ (h i)) * o) = dg (fun i => Units.mk0 _ (h' i)) * (wl r * o) := by
      rw [GeneralLinearForms.Proofs₂.ParameterListDuality.transpose_inv_mul, transposeInv_torusDiag, tinv_eq_self_of_uk o ho, ← mul_assoc, GeneralLinearForms.Proofs₂.ModulusPowerProductNorm.longElement_mul_torusDiag, mul_assoc]
      congr 2
      funext i
      apply Units.ext
      simp [ph]
    simp only [e]; ring
  · have h' : ¬ ∀ i, ph t i ≠ 0 := by
      push Not at h ⊢
      obtain ⟨i, hi⟩ := h
      exact ⟨Fin.rev i, by simp [ph, hi]⟩
    unfold inI
    rw [dif_neg h, dif_neg h', mul_zero]

theorem main : ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → IwasawaDecompositionBounds₂ → St_inv := by
  intro _ _ _ μ hμ r ν hν F
  have := hμ.1
  have := hν.1
  have hw := (hν.2.2 (wl r) GeneralLinearForms.Proofs₂.TelescopingExponentProduct₂.unitary_longElement).1
  constructor
  · unfold INi
    rw [trI μ ν (wl r) hw (fun p => inI F p.1 p.2)]
    refine integrable_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hν.2.1] with p hp
    exact pt F p.1 hp p.2
  · unfold UnipotentQuotientIntegral₄
    have e1 : ∫ o, ∫ t, inI (fun x => F (wl r * transposeInverse₃ x)) o t ∂(Measure.pi fun _ => μ) ∂ν =
        ∫ o, (fun o' => ∫ t, inI F o' t ∂(Measure.pi fun _ => μ)) ((MeasurableEquiv.mulLeft (wl r)) o) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hν.2.1] with o ho
      rw [← integral_inversionJacobian_mul μ (fun t => inI F ((MeasurableEquiv.mulLeft (wl r)) o) t)]
      congr 1; funext t
      exact pt F o ho t
    rw [e1]
    have e2 := integral_map_equiv (μ := ν) (MeasurableEquiv.mulLeft (wl r)) (fun o' => ∫ t, inI F o' t ∂(Measure.pi fun _ => μ))
    refine e2.symm.trans ?_
    have e3 : ν.map (MeasurableEquiv.mulLeft (wl r)) = ν := hw
    rw [e3]

end GeneralLinearForms.Proofs₂.GroupIntegralTransposeInverse
