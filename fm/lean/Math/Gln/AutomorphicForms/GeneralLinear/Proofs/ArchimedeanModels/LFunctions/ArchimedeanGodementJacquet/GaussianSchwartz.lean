import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.FiniteDimension
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Gaussians.PolynomialDecay

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetSchwartzFunctions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {n : ℕ}

def ga (x : Mx n ℝ) : ℝ := Real.exp (-Real.pi * ∑ a, ∑ b, x a b ^ 2)
def pr (a b : Fin n) : Mx n ℝ →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) b).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) a)
def GaussianDerivativeForm : Mx n ℝ →L[ℝ] (Mx n ℝ →L[ℝ] ℝ) := ∑ a, ∑ b, (-(2 * Real.pi)) • (pr a b).smulRight (pr a b)

lemma entryProj_apply (a b : Fin n) (x : Mx n ℝ) : pr a b x = x a b := rfl

lemma hasFDerivAt_ga (x : Mx n ℝ) : HasFDerivAt ga (ga x • GaussianDerivativeForm x) x := by
  have h1 : ∀ a b, HasFDerivAt (fun y : Mx n ℝ => y a b ^ 2) ((2 * x a b) • pr a b) x := fun a b => by
    have := ((pr a b).hasFDerivAt (x := x)).pow 2
    simpa [entryProj_apply] using this
  have h2 : HasFDerivAt (fun y : Mx n ℝ => ∑ a, ∑ b, y a b ^ 2) (∑ a, ∑ b, (2 * x a b) • pr a b) x :=
    HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ => h1 a b
  have h3 := (h2.const_mul (-Real.pi)).exp
  have e : GaussianDerivativeForm x = -Real.pi • ∑ a, ∑ b, (2 * x a b) • pr a b := by
    ext y
    simp only [GaussianDerivativeForm, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, entryProj_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e]
  exact h3

lemma nsq (x : Mx n ℝ) : ‖x‖ ^ 2 ≤ ∑ a, ∑ b, x a b ^ 2 := by
  have hS : ∀ a b, x a b ^ 2 ≤ ∑ a, ∑ b, x a b ^ 2 := fun a b =>
    (Finset.single_le_sum (f := fun b => x a b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, x a b ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))
  have : ‖x‖ ≤ Real.sqrt (∑ a, ∑ b, x a b ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun b =>
      Real.abs_le_sqrt (hS a b)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) this 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2

lemma gaussian_rapid_decay (N : ℕ) : ∃ C, ∀ x : Mx n ℝ, (1 + ‖x‖) ^ N * |ga x| ≤ C := by
  obtain ⟨C, hC⟩ := GeneralLinearForms.Proofs₂.GaussianDecay.gauss_dec Real.pi_pos N
  refine ⟨C, fun x => le_trans ?_ (hC ‖x‖ (norm_nonneg _))⟩
  unfold ga
  rw [abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have := nsq x
  nlinarith [Real.pi_pos]

lemma tgP (P : MvPolynomial (Fin n × Fin n) ℂ) :
    (fun x : Mx n ℝ => MvPolynomial.eval (fun p => (x p.1 p.2 : ℂ)) P).HasTemperateGrowth := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using Function.HasTemperateGrowth.const c
  | add p q hp hq =>
    have : (fun x : Mx n ℝ => MvPolynomial.eval (fun p => (x p.1 p.2 : ℂ)) (p + q)) =
        (fun x : Mx n ℝ => MvPolynomial.eval (fun p => (x p.1 p.2 : ℂ)) p) + fun x : Mx n ℝ => MvPolynomial.eval (fun p => (x p.1 p.2 : ℂ)) q := by
      funext x; simp
    rw [this]; exact hp.add hq
  | mul_X p r hp =>
    have : (fun x : Mx n ℝ => MvPolynomial.eval (fun p => (x p.1 p.2 : ℂ)) (p * MvPolynomial.X r)) =
        (fun x : Mx n ℝ => MvPolynomial.eval (fun p => (x p.1 p.2 : ℂ)) p) * ⇑(Complex.ofRealCLM.comp (pr r.1 r.2)) := by
      funext x; simp [entryProj_apply]
    rw [this]; exact hp.mul ((Complex.ofRealCLM.comp (pr r.1 r.2)).hasTemperateGrowth)

theorem exists_schwartzMap_eq {Ψ : Mx n ℝ → ℂ} (h : Ψ ∈ PolynomialGaussianFunctions n) : ∃ Ψ' : 𝓢(Mx n ℝ, ℂ), ∀ x, Ψ' x = Ψ x := by
  obtain ⟨P, hP⟩ := h
  have sm : ContDiff ℝ ∞ (ga : Mx n ℝ → ℝ) :=
    Real.contDiff_exp.comp (contDiff_const.mul (ContDiff.sum fun a _ => ContDiff.sum fun b _ => (contDiff_apply_apply ℝ ℝ a b).pow 2))
  refine ⟨⟨fun x => ga x • MvPolynomial.eval (fun p => (x p.1 p.2 : ℂ)) P, sm.smul (tgP P).1, fun k m =>
    GeneralLinearForms.Proofs₂.GaussianDecay.decay_of ga (fun x => GaussianDerivativeForm x) hasFDerivAt_ga GaussianDerivativeForm.hasTemperateGrowth gaussian_rapid_decay m ℂ _ (tgP P) k⟩, fun x => ?_⟩
  rw [hP]
  show ga x • (MvPolynomial.eval (fun p => (x p.1 p.2 : ℂ)) P : ℂ) = _
  rw [Complex.real_smul, mul_comm]; rfl

end GeneralLinearForms.Proofs₂.GodementJacquetSchwartzFunctions
