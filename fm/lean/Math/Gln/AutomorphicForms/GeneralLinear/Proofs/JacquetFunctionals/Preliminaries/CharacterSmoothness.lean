import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.FirstRowCell

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetCharacterSmoothness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

local notation "ω'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

lemma contDiff_rclike_re : ContDiff ℝ ω' (fun v : 𝕜 => RCLike.re v) := (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).contDiff
lemma contDiff_rclike_im : ContDiff ℝ ω' (fun v : 𝕜 => RCLike.im v) := (RCLike.imCLM : 𝕜 →L[ℝ] ℝ).contDiff
lemma contDiffAt_ofReal_comp {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P → ℝ} {p : P} (h : ContDiffAt ℝ ω' f p) : ContDiffAt ℝ ω' (fun q => (f q : ℂ)) p :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp p h

lemma contDiffAt_norm_of_ne_zero (v : 𝕜) (hv : v ≠ 0) : ContDiffAt ℝ ω' (fun v : 𝕜 => ‖v‖) v := by
  have e : (fun v : 𝕜 => ‖v‖) = fun v : 𝕜 => √(RCLike.re v * RCLike.re v + RCLike.im v * RCLike.im v) :=
    funext fun v => by rw [← RCLike.normSq_apply, RCLike.sqrt_normSq_eq_norm]
  rw [e]
  refine ContDiffAt.sqrt ((contDiff_rclike_re.mul contDiff_rclike_re).add (contDiff_rclike_im.mul contDiff_rclike_im)).contDiffAt ?_
  rw [← RCLike.normSq_apply]
  exact RCLike.normSq_eq_zero.not.mpr hv

lemma contDiff_cc : ContDiff ℝ ω' (fun v : 𝕜 => cc v) := by
  unfold cc
  exact (Complex.ofRealCLM.contDiff.comp contDiff_rclike_re).add ((Complex.ofRealCLM.contDiff.comp contDiff_rclike_im).mul contDiff_const)

lemma contDiffAt_zpow_of_ne_zero₃ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P → ℂ} {p : P} (h : ContDiffAt ℝ ω' f p) (h0 : f p ≠ 0) (i : ℤ) :
    ContDiffAt ℝ ω' (fun q => f q ^ i) p := by
  cases i with
  | ofNat k => simpa using h.pow k
  | negSucc k =>
    simp only [zpow_negSucc]
    exact (h.pow (k + 1)).inv (pow_ne_zero _ h0)

lemma cc_mul (u v : 𝕜) : cc (u * v) = cc u * cc v := by
  unfold cc
  apply Complex.ext <;> simp [RCLike.mul_re, RCLike.mul_im] <;> ring

lemma cc_ne (v : 𝕜) (hv : v ≠ 0) : cc v ≠ 0 := by
  intro h1
  unfold cc at h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp at hre him
  exact hv (RCLike.ext (by simpa using hre) (by simpa using him))

lemma log_modulus_mul₂ (u v : 𝕜) (hu : u ≠ 0) (hv : v ≠ 0) : Real.log (md (u * v)) = Real.log (md u) + Real.log (md v) := by
  unfold md
  rw [norm_mul, mul_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hu)) (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))]

theorem main : CharacterSmoothMultiplicative := by
  intro 𝕜 _ x s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hv' : v ≠ 0 := hv
    apply ContDiffAt.contDiffWithinAt
    have hN := contDiffAt_norm_of_ne_zero v hv'
    have hn0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv'
    have hL : ContDiffAt ℝ ω' (fun v : 𝕜 => ((Real.log (‖v‖ ^ dd 𝕜) : ℝ) : ℂ)) v := contDiffAt_ofReal_comp ((hN.pow _).log (pow_ne_zero _ hn0))
    have hq : ContDiffAt ℝ ω' (fun v : 𝕜 => cc v / (‖v‖ : ℂ)) v := by
      simp only [div_eq_mul_inv]
      exact contDiff_cc.contDiffAt.mul ((contDiffAt_ofReal_comp hN).inv (by exact_mod_cast hn0))
    have hF : ContDiffAt ℝ ω' (fun v : 𝕜 => (cc v / (‖v‖ : ℂ)) ^ x.1 * exp (x.2 * ((Real.log (‖v‖ ^ dd 𝕜) : ℝ) : ℂ)) * exp (s * ((Real.log (‖v‖ ^ dd 𝕜) : ℝ) : ℂ))) v :=
      ((contDiffAt_zpow_of_ne_zero₃ hq (div_ne_zero (cc_ne v hv') (by exact_mod_cast hn0)) x.1).mul (contDiffAt_const.mul hL).cexp).mul (contDiffAt_const.mul hL).cexp
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hv'] with u hu
    have hu' : u ≠ 0 := hu
    rw [dif_neg hu']
    rfl
  · intro u v
    unfold ArchimedeanWhittaker.ch
    rw [Units.val_mul, cc_mul, norm_mul, log_modulus_mul₂ _ _ u.ne_zero v.ne_zero]
    push_cast
    rw [mul_div_mul_comm, mul_zpow, mul_add, Complex.exp_add]
    ring
  · intro u v hu hv
    unfold mp
    rw [log_modulus_mul₂ _ _ hu hv]
    push_cast
    rw [mul_add, Complex.exp_add]
  · simp [ArchimedeanWhittaker.ch, cc, md]
  · simp [mp, md]
  · intro s' v
    unfold mp
    rw [add_mul, Complex.exp_add]

end GeneralLinearForms.Proofs₂.JacquetCharacterSmoothness
