import Gln.ArtinConjecture.GaloisFields.LFunctions.ArchimedeanFibreIntegral.IntegralIsForm
import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.CoefficientAtIdentity
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KernelIntegralOmega
open ArtinGalois.Z

theorem measurable_tE_comp_entry {α : Type} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] {n d : ℕ}
    (ξ' : GL (Fin n) ℂ →* Matrix (Fin d) (Fin d) ℂ) (m : ℕ) (P : Fin d → Fin d → MvPolynomial (Fin n × Fin n) ℂ)
    (hP : ∀ g i j, ξ' g i j * g.val.det ^ m = MvPolynomial.eval (fun x => g.val x.1 x.2) (P i j))
    (f : α → Matrix (Fin n) (Fin n) ℂ) (hf : Continuous f) (i j : Fin d) :
    Measurable fun a => ArtinGaloisProofs.GindikinIntegralSplit.tE ξ' (f a) i j := by
  have e : (fun a => ArtinGaloisProofs.GindikinIntegralSplit.tE ξ' (f a) i j) = fun a => if (f a).det ≠ 0 then
      MvPolynomial.eval (fun x => f a x.1 x.2) (P i j) / (f a).det ^ m else 0 := by
    funext a
    unfold ArtinGaloisProofs.GindikinIntegralSplit.tE
    split_ifs with h
    · rw [eq_div_iff (pow_ne_zero _ h)]
      exact hP (GeneralLinearGroup.mkOfDetNeZero (f a) h) i j
    · rfl
  rw [e]
  refine Measurable.ite ?_ ?_ measurable_const
  · exact hf.matrix_det.measurable (measurableSet_singleton (0 : ℂ)).compl
  · exact ((MvPolynomial.continuous_eval (P i j)).comp
      (continuous_pi fun x => hf.matrix_elem x.1 x.2)).measurable.div (hf.matrix_det.pow m).measurable

section X
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem u_cont (x : X.H) (σ : X.Φ) : Continuous fun x' : X.H => X.u x x' 1 σ := by
  unfold Setup.u
  exact ((ArtinGaloisProofs.z6quo.continuous_hermitianMatrix₂.comp (continuous_apply σ)).matrix_mul continuous_const).matrix_mul continuous_const

theorem continuous_du (x : X.H) (w : X.H × X.H) (σ : X.Φ) : Continuous fun x' : X.H => X.du x x' 1 w σ := by
  unfold Setup.du
  exact continuous_const.sub (((u_cont X x σ).matrix_mul continuous_const).matrix_mul continuous_const)

theorem Q_meas (x : X.H) (b b' : X.δ) : Measurable fun x' : X.H => X.Q x x' 1 b b' := by
  have hfac : ∀ σ : K →+* ℂ, Measurable fun x' : X.H => ArtinGaloisProofs.GindikinIntegralSplit.tE (X.ξ σ)
      (if h : σ ∈ X.Φ then (X.u x x' 1 ⟨σ, h⟩)⁻¹ else (1 : GL (Fin N) K).val.map σ) (b σ) (b' σ) := by
    intro σ
    by_cases h : σ ∈ X.Φ
    · simp only [dif_pos h]
      obtain ⟨ξ', hξ', hw⟩ := X.hw σ
      obtain ⟨m, P, hP⟩ := hw.1
      have e : (fun x' : X.H => ArtinGaloisProofs.GindikinIntegralSplit.tE (X.ξ σ) (X.u x x' 1 ⟨σ, h⟩)⁻¹ (b σ) (b' σ)) =
          fun x' => ArtinGaloisProofs.GindikinIntegralSplit.tE ξ' (X.u x x' 1 ⟨σ, h⟩) (b' σ) (b σ) :=
        funext fun x' => ArtinGaloisProofs.GindikinIntegralSplit.tE_inv_eq_contragredient X.pos (X.ξ σ) ξ' hξ' _ _ _
      rw [e]
      exact measurable_tE_comp_entry ξ' m P hP _ (u_cont X x _) _ _
    · simp only [dif_neg h]
      exact measurable_const
  have e : (fun x' : X.H => X.Q x x' 1 b b') = fun x' => (∏ σ : X.Φ, (X.u x x' 1 σ).det ^ (-(N : ℤ))) *
      ∏ σ : K →+* ℂ, ArtinGaloisProofs.GindikinIntegralSplit.tE (X.ξ σ)
        (if h : σ ∈ X.Φ then (X.u x x' 1 ⟨σ, h⟩)⁻¹ else (1 : GL (Fin N) K).val.map σ) (b σ) (b' σ) := rfl
  rw [e]
  refine Measurable.mul ?_ (Finset.measurable_prod _ fun σ _ => hfac σ)
  refine Finset.measurable_prod _ fun σ _ => ?_
  simp only [_root_.zpow_neg, zpow_natCast]
  exact ((u_cont X x σ).matrix_det.measurable.pow_const N).inv

theorem aestronglyMeasurable_smul_sum_mulVec {T : Type} [Fintype T] {μ : Measure X.H} (c : X.H → ℂ) (d : T → X.H → ℂ)
    (Qm : X.H → Matrix X.δ X.δ ℂ) (y : T → X.H → X.δ → ℂ) (hc : AEMeasurable c μ)
    (hd : ∀ τ, AEMeasurable (d τ) μ) (hQ : ∀ b b', AEMeasurable (fun x' => Qm x' b b') μ)
    (hy : ∀ τ b', AEMeasurable (fun x' => y τ x' b') μ) :
    AEStronglyMeasurable (fun x' => c x' • ∑ τ, d τ x' • (Qm x' *ᵥ y τ x')) μ := by
  refine aestronglyMeasurable_iff_aemeasurable.2 (aemeasurable_pi_iff.2 fun b => ?_)
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  exact hc.mul (Finset.aemeasurable_fun_sum _ fun τ _ =>
    (hd τ).mul (Finset.aemeasurable_fun_sum _ fun b' _ => (hQ b b').mul (hy τ b')))

theorem operatorIntegrand_aestronglyMeasurable {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) (s : ℂ) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) :
    AEStronglyMeasurable (ArtinGaloisProofs.KernelOperatorEquivariance.operatorIntegrand X η s x a v) (volume.restrict X.cone) := by
  have hηc : ∀ (W : Fin X.q → X.H) (b' : X.δ), AEMeasurable (fun x' => η x' a W b') (volume.restrict X.cone) :=
    fun W b' => by
      have hcont : ContinuousOn (fun x' => η x' a W b') X.cone :=
        ((continuous_apply b').comp (continuous_eval_const W)).comp_continuousOn (hη.smooth a).continuousOn
      exact hcont.aemeasurable (ArtinGaloisProofs.z6quo.cone_meas X)
  have hc : Measurable fun x' : X.H => ((X.detProduct₂ x' / X.detProduct₂ x : ℝ) : ℂ) ^ s *
      (((Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ * cexp (-∑ σ, (X.u x x' 1 σ).trace) := by
    refine ((Complex.measurable_ofReal.comp ((ArtinGaloisProofs.z6quo.continuous_dete₂ X).measurable.div_const _)).pow_const s).mul_const _
      |>.mul ?_
    exact (Complex.continuous_exp.comp (continuous_neg.comp (continuous_finsetSum _ fun σ _ =>
      (u_cont X x σ).matrix_trace))).measurable
  unfold ArtinGaloisProofs.KernelOperatorEquivariance.operatorIntegrand
  refine aestronglyMeasurable_smul_sum_mulVec X _ (fun τ x' => ((Equiv.Perm.sign τ : ℤ) : ℂ) * (Matrix.of fun i j : X.ι =>
      X.du x x' 1 (Sum.elim (fun i => ((0 : X.H), X.e i)) (fun i => (v i, (0 : X.H))) (τ (.inl i))) j.1 j.2.1 j.2.2).det)
    (fun x' => X.Q x x' 1) (fun τ x' => η x' a fun i =>
      (Sum.elim (fun i => ((0 : X.H), X.e i)) (fun i => (v i, (0 : X.H))) (τ (.inr i))).2)
    hc.aemeasurable (fun τ => ?_) (fun b b' => (Q_meas X x b b').aemeasurable) (fun τ b' => hηc _ b')
  refine (Continuous.measurable ?_).aemeasurable
  exact continuous_const.mul (continuous_matrix fun i j => ((continuous_du X x _ _).matrix_elem _ _)).matrix_det

end X
end ArtinGaloisProofs.KernelIntegralOmega
