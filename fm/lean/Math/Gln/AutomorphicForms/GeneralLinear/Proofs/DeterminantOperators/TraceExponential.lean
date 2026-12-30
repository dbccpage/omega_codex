import Gln.AutomorphicForms.GeneralLinear.Proofs.DeterminantOperators.IntegrationByParts

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TraceExponentialLinearForm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.WhittakerRays GeneralLinearForms.DeterminantOperators

variable {k : Type} [Field k] [NumberField k]

def TraceDotProductFunctional {m : ℕ} (u : Fin m → EE k) : (Fin m → EE k) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Algebra.trace ℝ (EE k) (x ⬝ᵥ u)
      map_add' := fun x y => by rw [add_dotProduct, map_add]
      map_smul' := fun r x => by rw [smul_dotProduct, map_smul]; rfl }

theorem Lu_apply_eq_trace_dotProduct {m : ℕ} (u x : Fin m → EE k) : TraceDotProductFunctional u x = Algebra.trace ℝ (EE k) (x ⬝ᵥ u) := rfl

theorem conj_traceExp_dotProduct {m : ℕ} (u x : Fin m → EE k) : conj (ee (x ⬝ᵥ u)) = exp (-(2 * Real.pi * I) * (TraceDotProductFunctional u x : ℂ)) := by
  rw [ee, ← Complex.exp_conj, Lu_apply_eq_trace_dotProduct]
  congr 1
  simp only [map_mul, conj_ofReal, conj_I, map_ofNat]
  ring

theorem main : ArchimedeanTraceOfSection → EmbeddingRingMapSection → PartialDerivativeFourier := by
  intro htr _ k _ _ m σ p b u hb hc
  have bs0 : BorelSpace (EE k) := Prod.borelSpace
  have bs : BorelSpace (Fin m → EE k) := Pi.borelSpace
  have i1 : (volume : Measure (EE k)).IsAddHaarMeasure := inferInstance
  have i2 : MeasurableAdd (EE k) := inferInstance
  have i3 : SigmaFinite (volume : Measure (EE k)) := inferInstance
  have i4 : (volume : Measure (Fin m → EE k)).IsAddHaarMeasure := inferInstance
  have hd : (dgS σ : ℂ) ≠ 0 := by
    unfold dgS; split_ifs <;> norm_num
  have hL : ∀ c : ℂ, (TraceDotProductFunctional u (Pi.single p (uS σ c)) : ℝ) = dgS σ * (c * sS σ (u p)).re := fun c => by
    rw [Lu_apply_eq_trace_dotProduct, single_dotProduct, htr]
  have h1 := parts (volume : Measure (Fin m → EE k)) (TraceDotProductFunctional u) (-(2 * Real.pi * I)) b hb hc (Pi.single p (uS σ 1))
  have h2 := parts (volume : Measure (Fin m → EE k)) (TraceDotProductFunctional u) (-(2 * Real.pi * I)) b hb hc (Pi.single p (uS σ I))
  have hb' : ∀ w, Continuous fun x => fderiv ℝ b x w := fun w => (hb.continuous_fderiv (by simp)).clm_apply continuous_const
  have hEc : Continuous fun x => exp (-(2 * Real.pi * I) * (TraceDotProductFunctional u x : ℂ)) := by fun_prop
  have hi : ∀ w, Integrable (fun x => exp (-(2 * Real.pi * I) * (TraceDotProductFunctional u x : ℂ)) * fderiv ℝ b x w) := fun w =>
    (hEc.mul (hb' w)).integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) w).mul_left
  unfold tE
  simp only [conj_traceExp_dotProduct, dS]
  have e : ∀ x, exp (-(2 * Real.pi * I) * (TraceDotProductFunctional u x : ℂ)) * ((fderiv ℝ b x (Pi.single p (uS σ 1)) - I * fderiv ℝ b x (Pi.single p (uS σ I))) / dgS σ)
      = (dgS σ : ℂ)⁻¹ * (exp (-(2 * Real.pi * I) * (TraceDotProductFunctional u x : ℂ)) * fderiv ℝ b x (Pi.single p (uS σ 1))
        - I * (exp (-(2 * Real.pi * I) * (TraceDotProductFunctional u x : ℂ)) * fderiv ℝ b x (Pi.single p (uS σ I)))) := fun x => by
    rw [div_eq_mul_inv]; ring
  simp only [e]
  rw [integral_const_mul, integral_sub (hi _) ((hi _).const_mul _), integral_const_mul, h1, h2, hL, hL]
  have hs : sS σ (u p) = ((sS σ (u p)).re : ℂ) + (sS σ (u p)).im * I := (re_add_im _).symm
  generalize (∫ x, exp (-(2 * Real.pi * I) * (TraceDotProductFunctional u x : ℂ)) * b x) = J
  generalize sS σ (u p) = s at *
  conv_rhs => rw [hs]
  simp only [one_mul, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, ofReal_mul, ofReal_natCast, ofReal_neg]
  field_simp
  ring_nf

end GeneralLinearForms.Proofs₂.TraceExponentialLinearForm
