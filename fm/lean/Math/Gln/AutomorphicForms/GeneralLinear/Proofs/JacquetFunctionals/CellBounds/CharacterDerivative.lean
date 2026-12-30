import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.CellBounds.LieDerivativeExpansion

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CellWordDerivatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def eu (c : 𝕜) (u : ℝ) : 𝕜ˣ := (NormedSpace.isUnit_exp (u • c)).unit

theorem expUnit_zero₅ (c : 𝕜) : eu c 0 = 1 := by
  apply Units.ext; simp [eu]

theorem hasDerivAt_eu_val_zero (c : 𝕜) : HasDerivAt (fun u => (eu c u).val) c 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) c 0
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact h

theorem re_d {d : ℝ → 𝕜} {d' : 𝕜} (h : HasDerivAt d d' 0) : HasDerivAt (fun u => RCLike.re (d u)) (RCLike.re d') 0 :=
  (RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt 0 h
theorem im_d {d : ℝ → 𝕜} {d' : 𝕜} (h : HasDerivAt d d' 0) : HasDerivAt (fun u => RCLike.im (d u)) (RCLike.im d') 0 :=
  (RCLike.imCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt 0 h

theorem nrm_d {d : ℝ → 𝕜} {d' : 𝕜} (h : HasDerivAt d d' 0) (h0 : d 0 = 1) : HasDerivAt (fun u => ‖d u‖) (RCLike.re d') 0 := by
  have e : (fun u => ‖d u‖) = fun u => Real.sqrt (RCLike.re (d u) * RCLike.re (d u) + RCLike.im (d u) * RCLike.im (d u)) := by
    ext u; rw [← RCLike.normSq_apply, RCLike.sqrt_normSq_eq_norm]
  rw [e]
  have := (((re_d h).mul (re_d h)).add ((im_d h).mul (im_d h))).sqrt (by simp [h0])
  refine HasDerivAt.congr_deriv this ?_
  simp [h0]

theorem hasDerivAt_log_modulus {d : ℝ → 𝕜} {d' : 𝕜} (h : HasDerivAt d d' 0) (h0 : d 0 = 1) {c : 𝕜} (hc : c ≠ 0) :
    HasDerivAt (fun u => Real.log (md (c * d u))) (dd 𝕜 * RCLike.re d') 0 := by
  have e : (fun u => Real.log (md (c * d u))) = fun u => (dd 𝕜 : ℝ) * Real.log (‖c‖ * ‖d u‖) := by
    ext u; rw [md, Real.log_pow, norm_mul]
  rw [e]
  have := (((nrm_d h h0).const_mul ‖c‖).log (by simp [h0, hc])).const_mul (dd 𝕜 : ℝ)
  refine HasDerivAt.congr_deriv this ?_
  simp [h0]; left; field_simp

theorem mp_d {d : ℝ → 𝕜} {d' : 𝕜} (h : HasDerivAt d d' 0) (h0 : d 0 = 1) {c : 𝕜} (hc : c ≠ 0) (s : ℂ) :
    HasDerivAt (fun u => mp (c * d u) s) (mp c s * (s * (dd 𝕜 * RCLike.re d' : ℝ))) 0 := by
  have := ((hasDerivAt_log_modulus h h0 hc).ofReal_comp.const_mul s).cexp
  simp only [h0, mul_one] at this
  exact this

theorem cc_d {d : ℝ → 𝕜} {d' : 𝕜} (h : HasDerivAt d d' 0) : HasDerivAt (fun u => cc (d u)) (cc d') 0 :=
  (re_d h).ofReal_comp.add ((im_d h).ofReal_comp.mul_const I)

theorem hasDerivAt_archimedeanChar_comp {d : ℝ → 𝕜ˣ} {d' : 𝕜} (h : HasDerivAt (fun u => (d u).val) d' 0) (h0 : d 0 = 1) (e : CharacterEntry) :
    HasDerivAt (fun u => ch e (d u)) (e.1 * (RCLike.im d' * I) + e.2 * (dd 𝕜 * RCLike.re d' : ℝ)) 0 := by
  have h0' : (fun u => (d u).val) 0 = 1 := by simp [h0]
  have h1 := (cc_d h).div (nrm_d h h0').ofReal_comp (by simp [h0])
  have h2 : HasDerivAt (fun u => (cc (d u).val / ‖(d u).val‖) ^ e.1) (e.1 * (RCLike.im d' * I)) 0 := by
    have := (hasDerivAt_zpow e.1 (cc (d 0).val / ‖(d 0).val‖) (Or.inl (by simp [h0, cc]))).comp (0 : ℝ) h1
    refine HasDerivAt.congr_deriv this ?_
    simp [h0, cc]
  have h3 := mp_d h h0' (one_ne_zero) e.2
  simp only [one_mul] at h3
  have := h2.mul h3
  refine HasDerivAt.congr_deriv this ?_
  simp [h0, cc, mp, md]

end GeneralLinearForms.Proofs₂.CellWordDerivatives
