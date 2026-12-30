import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.GroupIntegrals.CoordinateInversion
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UnipotentIntegralBound.InnerIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UnipotentIntegralBound.CharacterNorm
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.CapelliTransposeInverse

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GroupIntegralTransposeInverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {r : ℕ}

def ph (t : Fin r → ℝ) : Fin r → ℝ := fun i => (t (Fin.rev i))⁻¹
theorem ph_involutive_apply (t : Fin r → ℝ) : ph (ph t) = t := by funext i; simp [ph]
theorem measurable_ph₂ : Measurable (ph : (Fin r → ℝ) → Fin r → ℝ) := measurable_pi_lambda fun i => (measurable_pi_apply _).inv
def phE : (Fin r → ℝ) ≃ᵐ (Fin r → ℝ) := ⟨⟨ph, ph, ph_involutive_apply, ph_involutive_apply⟩, measurable_ph₂, measurable_ph₂⟩

theorem map_withDensity_inversionJacobian (μ : Measure ℝ) [μ.IsAddHaarMeasure] :
    ((Measure.pi fun _ : Fin r => μ).withDensity fun t => ENNReal.ofReal (InversionJacobian t)).map ph = Measure.pi fun _ : Fin r => μ := by
  have e : (ph : (Fin r → ℝ) → Fin r → ℝ) = (fun t i => t (Fin.rev i)) ∘ ps := rfl
  rw [e, ← Measure.map_map (measurable_pi_lambda fun _ => measurable_pi_apply _) ps_meas, mapA, map_pi_comp_rev]

theorem integral_inversionJacobian_mul (μ : Measure ℝ) [μ.IsAddHaarMeasure] (g : (Fin r → ℝ) → ℂ) :
    ∫ t, (InversionJacobian t : ℂ) * g (ph t) ∂(Measure.pi fun _ : Fin r => μ) = ∫ t, g t ∂(Measure.pi fun _ : Fin r => μ) := by
  conv_rhs => rw [← map_withDensity_inversionJacobian μ]
  have := integral_map_equiv (μ := (Measure.pi fun _ : Fin r => μ).withDensity fun t => ENNReal.ofReal (InversionJacobian t)) phE g
  refine Eq.trans ?_ this.symm
  rw [integral_withDensity_eq_integral_toReal_smul measurable_Jr.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext t
  rw [ENNReal.toReal_ofReal (Jr_nonneg t), Complex.real_smul]; rfl

theorem trI (μ : Measure ℝ) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin r) ℝ)) [SFinite ν] (κ : GL (Fin r) ℝ) (hκ : ν.map (κ * ·) = ν)
    (G : GL (Fin r) ℝ × (Fin r → ℝ) → ℂ) : Integrable G (ν.prod (Measure.pi fun _ : Fin r => μ)) ↔
      Integrable (fun p => (InversionJacobian p.2 : ℂ) * G (κ * p.1, ph p.2)) (ν.prod (Measure.pi fun _ : Fin r => μ)) := by
  have e1 : ν.prod (Measure.pi fun _ : Fin r => μ) =
      (ν.prod ((Measure.pi fun _ : Fin r => μ).withDensity fun t => ENNReal.ofReal (InversionJacobian t))).map ((MeasurableEquiv.mulLeft κ).prodCongr phE) := by
    conv_lhs => rw [← map_withDensity_inversionJacobian μ, ← hκ]
    exact Measure.map_prod_map _ _ (measurable_const_mul κ) measurable_ph₂
  conv_lhs => rw [e1]
  rw [((MeasurableEquiv.mulLeft κ).prodCongr phE).measurableEmbedding.integrable_map_iff, prod_withDensity_right measurable_Jr.ennreal_ofReal,
    integrable_withDensity_iff_integrable_smul' (f := fun z : GL (Fin r) ℝ × (Fin r → ℝ) => ENNReal.ofReal (InversionJacobian z.2)) (measurable_Jr.comp measurable_snd).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine iff_of_eq (congrArg (fun f => Integrable f _) (funext fun p => ?_))
  rw [ENNReal.toReal_ofReal (Jr_nonneg _), Complex.real_smul]; rfl

theorem md_real_eq_abs (t : ℝ) : md t = |t| := by simp [md, dd]
theorem mp_inv (t : ℝ) (s : ℂ) : mp t⁻¹ s = mp t (-s) := by
  unfold mp; rw [md_real_eq_abs, md_real_eq_abs, abs_inv, Real.log_inv]; push_cast; ring_nf
theorem mp_add (t : ℝ) (s s' : ℂ) : mp t (s + s') = mp t s * mp t s' := by
  unfold mp; rw [← Complex.exp_add]; ring_nf
theorem mp_two {t : ℝ} (h : t ≠ 0) : mp t 2 = ((t ^ 2 : ℝ) : ℂ) := by
  unfold mp
  rw [md_real_eq_abs, ← sq_abs t, ← Real.exp_log (abs_pos.2 h), Real.log_exp, ← Real.exp_nat_mul]
  push_cast; rfl

theorem scal (t : Fin r → ℝ) (h : ∀ i, t i ≠ 0) :
    ∏ i : Fin r, mp (t i) (2 * i.val - r) = (InversionJacobian t : ℂ) * ∏ i : Fin r, mp (ph t i) (2 * i.val - r) := by
  rw [← Equiv.prod_comp Fin.revPerm (fun i : Fin r => mp (ph t i) (2 * i.val - r)), InversionJacobian]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e : ph t (Fin.revPerm i) = (t i)⁻¹ := by simp [ph]
  have e2 : (((Fin.revPerm i : Fin r).val : ℕ) : ℂ) = (r : ℂ) - (i.val + 1) := by
    rw [Fin.revPerm_apply, Fin.val_rev, Nat.cast_sub (by omega)]; push_cast; rfl
  rw [e, e2, mp_inv, show -(2 * ((r : ℂ) - (i.val + 1)) - r) = (2 * i.val - r) + 2 by ring, mp_add, mp_two (h i)]
  have : ((t i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h i
  push_cast
  field_simp

end GeneralLinearForms.Proofs₂.GroupIntegralTransposeInverse
