import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.Factorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.RealOrComplex

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuasiCharacterDerivative
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def Ach (x : CharacterEntry) (s : ℂ) (v : 𝕜) : ℂ := (cc v / (‖v‖ : ℂ)) ^ x.1 * exp (x.2 * ((Real.log (‖v‖ ^ dd 𝕜) : ℝ) : ℂ)) * exp (s * ((Real.log (‖v‖ ^ dd 𝕜) : ℝ) : ℂ))

lemma Ach_eq (x : CharacterEntry) (s : ℂ) (t : 𝕜ˣ) : ArchimedeanWhittaker.ch x t * mp t.val s = Ach x s t.val := rfl

lemma cc_line (u : 𝕜) (t : ℝ) : cc (1 + (t : 𝕜) * u) = 1 + (t : ℂ) * cc u := by
  unfold cc
  simp only [map_add, RCLike.one_re, RCLike.one_im, RCLike.re_ofReal_mul, RCLike.im_ofReal_mul]
  push_cast; ring

lemma norm_line (u : 𝕜) (t : ℝ) : ‖1 + (t : 𝕜) * u‖ = √((1 + t * RCLike.re u) ^ 2 + (t * RCLike.im u) ^ 2) := by
  rw [← RCLike.sqrt_normSq_eq_norm, RCLike.normSq_apply]
  simp only [map_add, RCLike.one_re, RCLike.one_im, RCLike.re_ofReal_mul, RCLike.im_ofReal_mul, zero_add]
  congr 1; ring

lemma cc_one : cc (1 : 𝕜) = 1 := by simp [cc]

theorem dN (u : 𝕜) : HasDerivAt (fun t : ℝ => ‖1 + (t : 𝕜) * u‖) (RCLike.re u) 0 := by
  simp only [norm_line]
  have h1 : HasDerivAt (fun t : ℝ => 1 + t * RCLike.re u) (RCLike.re u) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (RCLike.re u)).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => t * RCLike.im u) (RCLike.im u) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (RCLike.im u)
  have hP := (h1.pow 2).add (h2.pow 2)
  have hs := hP.sqrt (by simp)
  exact hs.congr_deriv (by simp)

theorem dA (x : CharacterEntry) (s : ℂ) (u : 𝕜) : HasDerivAt (fun t : ℝ => Ach x s (1 + (t : 𝕜) * u))
    ((x.1 : ℂ) * (I * (RCLike.im u : ℝ)) + (x.2 + s) * (dd 𝕜 : ℂ) * (RCLike.re u : ℝ)) 0 := by
  have hN := dN u
  have hL : HasDerivAt (fun t : ℝ => Real.log (‖1 + (t : 𝕜) * u‖ ^ dd 𝕜)) ((dd 𝕜 : ℝ) * RCLike.re u) 0 :=
    ((hN.pow (dd 𝕜)).log (by simp)).congr_deriv (by simp)
  have hLc := hL.ofReal_comp
  have hcc : HasDerivAt (fun t : ℝ => cc (1 + (t : 𝕜) * u)) (cc u) 0 := by
    simp only [cc_line]
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (cc u)).const_add 1
    simpa using this
  have hq : HasDerivAt (fun t : ℝ => cc (1 + (t : 𝕜) * u) / (‖1 + (t : 𝕜) * u‖ : ℂ)) (cc u - (RCLike.re u : ℝ)) 0 :=
    (hcc.div hN.ofReal_comp (by simp)).congr_deriv (by simp [cc_one])
  have hq0 : cc (1 + ((0 : ℝ) : 𝕜) * u) / (‖1 + ((0 : ℝ) : 𝕜) * u‖ : ℂ) = 1 := by simp [cc_one]
  have hz : HasDerivAt (fun t : ℝ => (cc (1 + (t : 𝕜) * u) / (‖1 + (t : 𝕜) * u‖ : ℂ)) ^ x.1) ((x.1 : ℂ) * (cc u - (RCLike.re u : ℝ))) 0 := by
    have h1 : HasDerivAt (fun w : ℂ => w ^ x.1) ((x.1 : ℂ) * 1 ^ (x.1 - 1)) (cc (1 + ((0 : ℝ) : 𝕜) * u) / (‖1 + ((0 : ℝ) : 𝕜) * u‖ : ℂ)) := by
      rw [hq0]; exact hasDerivAt_zpow x.1 1 (Or.inl one_ne_zero)
    have := HasDerivAt.scomp (g₁ := fun w : ℂ => w ^ x.1) (h := fun t : ℝ => cc (1 + (t : 𝕜) * u) / (‖1 + (t : 𝕜) * u‖ : ℂ)) 0 h1 hq
    exact this.congr_deriv (by rw [_root_.one_zpow, mul_one, smul_eq_mul, mul_comm])
  have he1 := (hLc.const_mul x.2).cexp
  have he2 := (hLc.const_mul s).cexp
  have := (hz.mul he1).mul he2
  unfold Ach
  refine this.congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [hq0]
  simp only [RCLike.ofReal_zero, zero_mul, add_zero, norm_one, one_pow, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, _root_.one_zpow, mul_one, one_mul]
  unfold cc
  push_cast; ring

end GeneralLinearForms.Proofs₂.QuasiCharacterDerivative
