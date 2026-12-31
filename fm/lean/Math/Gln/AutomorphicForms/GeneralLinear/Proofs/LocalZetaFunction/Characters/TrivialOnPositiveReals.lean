import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Characters.FiniteOrderOnUnits

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.CuspFormsOnGL1
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co (blockScalar_mul)

variable {k : Type} [Field k] [NumberField k]

theorem exp_val (t : ℝ) : NormedSpace.exp ((t : ℝ) • (single 0 0 1 : Matrix (Fin 1) (Fin 1) ℝ)) = diagonal fun _ => Real.exp t := by
  have h : (t : ℝ) • (single 0 0 1 : Matrix (Fin 1) (Fin 1) ℝ) = diagonal fun _ => t := by
    ext i j
    fin_cases i; fin_cases j
    simp
  rw [h, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]

theorem exp_smul_single_eq_scalar_GL1 (t : ℝ) : (Matrix.isUnit_exp ((t : ℝ) • (single 0 0 1 : Matrix (Fin 1) (Fin 1) ℝ))).unit = blockScalarDiagonal 1 (Units.mk0 (Real.exp t) (Real.exp_pos t).ne') := by
  refine Units.ext ?_
  rw [IsUnit.unit_spec, exp_val]
  show _ = Matrix.diagonal _
  congr 1
  funext a
  have : a.val < 1 := a.2
  simp

theorem lie_single_eq_zero_GL1 {H : Type} [Group H] (j : GL (Fin 1) ℝ →* H) {φ : H → ℂ} (hI : InfAt j φ {0}) (g : H) : lie j (single 0 0 1) φ g = 0 := by
  have h := hI.2.2 0 g
  unfold capelli at h
  rw [Fintype.sum_unique] at h
  have hp : (default : Equiv.Perm (Fin 1)) = 1 := Subsingleton.elim _ _
  rw [hp] at h
  have h0 : lie j (0 : Matrix (Fin 1) (Fin 1) ℝ) φ g = 0 := by
    unfold lie
    simp
  simpa [List.finRange_succ, elementaryLieDerivative, h0] using h

theorem pos_one {H : Type} [Group H] (j : GL (Fin 1) ℝ →* H) {φ : H → ℂ} (hI : InfAt j φ {0}) {c : H → ℂ} (hχ : ∀ y g, φ (g * y) = c y * φ g) {g₀ : H} (hg₀ : φ g₀ ≠ 0)
    (x : ℝˣ) (hx : 0 < x.val) : c (j (blockScalarDiagonal 1 x)) = 1 := by
  have c1 : c 1 = 1 := by
    have := hχ 1 g₀
    rw [mul_one] at this
    exact mul_right_cancel₀ hg₀ (this.symm.trans (one_mul _).symm)
  have cm : ∀ a b, c (a * b) = c a * c b := fun a b => by
    have := hχ (a * b) g₀
    rw [← mul_assoc, hχ b, hχ a, ← mul_assoc, mul_comm (c b)] at this
    exact (mul_right_cancel₀ hg₀ this).symm
  obtain ⟨a, ha⟩ : ∃ a : ℝ → ℂ, a = fun t => c (j (blockScalarDiagonal 1 (Units.mk0 (Real.exp t) (Real.exp_pos t).ne'))) := ⟨_, rfl⟩
  have aadd : ∀ s t, a (s + t) = a s * a t := fun s t => by
    rw [ha]
    show c _ = c _ * c _
    rw [← cm, ← map_mul, ← blockScalar_mul]
    congr 3
    exact Units.ext (Real.exp_add s t)
  have eF : (fun t : ℝ => φ (g₀ * j (Matrix.isUnit_exp ((t : ℝ) • (single 0 0 1 : Matrix (Fin 1) (Fin 1) ℝ))).unit)) = fun t => a t * φ g₀ := by
    funext t; rw [exp_smul_single_eq_scalar_GL1, hχ, ha]
  have d0 : HasDerivAt a 0 0 := by
    obtain ⟨Φ, hΦ, hΦ'⟩ := hI.2.1 g₀
    have hd : DifferentiableAt ℝ (fun t : ℝ => φ (g₀ * j (Matrix.isUnit_exp ((t : ℝ) • (single 0 0 1 : Matrix (Fin 1) (Fin 1) ℝ))).unit)) 0 := by
      have e2 : (fun t : ℝ => φ (g₀ * j (Matrix.isUnit_exp ((t : ℝ) • (single 0 0 1 : Matrix (Fin 1) (Fin 1) ℝ))).unit)) = Φ ∘ fun t : ℝ => fun _ _ : Fin 1 => Real.exp t := by
        funext t
        rw [hΦ', IsUnit.unit_spec, exp_val]
        show Φ _ = Φ _
        congr 1
        funext i i'
        have : i = i' := Subsingleton.elim _ _
        subst this
        exact Matrix.diagonal_apply_eq _ _
      rw [e2]
      have op : {x : Fin 1 → Fin 1 → ℝ | (Matrix.of x).det ≠ 0} ∈ 𝓝 (fun _ _ : Fin 1 => Real.exp 0) := by
        have : IsOpen {x : Fin 1 → Fin 1 → ℝ | (Matrix.of x).det ≠ 0} := by
          simp only [Matrix.det_fin_one, Matrix.of_apply]
          exact isOpen_ne.preimage (by fun_prop : Continuous fun x : Fin 1 → Fin 1 → ℝ => x 0 0)
        exact this.mem_nhds (by simp [Matrix.det_fin_one])
      refine ((hΦ.contDiffAt op).differentiableAt (by simp)).comp 0 ?_
      exact differentiableAt_pi.2 fun _ => differentiableAt_pi.2 fun _ => Real.differentiableAt_exp
    have hl := lie_single_eq_zero_GL1 j hI g₀
    unfold lie at hl
    have hl' : deriv (fun t : ℝ => φ (g₀ * j (Matrix.isUnit_exp ((t : ℝ) • (single 0 0 1 : Matrix (Fin 1) (Fin 1) ℝ))).unit)) 0 = 0 := hl
    have h1 := hd.hasDerivAt
    rw [hl', eF] at h1
    have h2 := h1.div_const (φ g₀)
    simpa [mul_div_cancel_right₀ _ hg₀] using h2
  have dt : ∀ t, HasDerivAt a 0 t := fun t => by
    have h1 : HasDerivAt (fun x => a (x - t)) 0 t := HasDerivAt.comp_sub_const t t (by rwa [sub_self])
    have h2 := h1.const_mul (a t)
    rw [mul_zero] at h2
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    show a x = a t * a (x - t)
    rw [← aadd]; congr 1; ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (dt t).differentiableAt) (fun t => (dt t).deriv) (Real.log x.val) 0
  have a0 : a 0 = 1 := by
    rw [ha]
    show c (j (blockScalarDiagonal 1 (Units.mk0 (Real.exp 0) _))) = 1
    rw [show (Units.mk0 (Real.exp 0) (Real.exp_pos 0).ne') = 1 from Units.ext Real.exp_zero, dia_one_one_eq_one, map_one, c1]
  rw [a0, ha] at hconst
  rw [← hconst]
  show c _ = c _
  congr 3
  exact Units.ext (Real.exp_log hx).symm

end GeneralLinearForms.Proofs₂.CuspFormsOnGL1
