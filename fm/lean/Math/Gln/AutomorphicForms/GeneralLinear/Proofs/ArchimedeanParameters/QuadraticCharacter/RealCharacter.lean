import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticCharacter.RealCharacterClassification
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.EmbeddingContinuity

open Filter Complex Matrix MeasureTheory NumberField RamanujanSelberg
open scoped Classical ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticRealCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

section
variable {R : Type} [CommRing R]
theorem eq_scalar_det_rank_one (h : GL (Fin 1) R) : h = blockScalarDiagonal 1 (GeneralLinearGroup.det h) := by
  apply Units.ext
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [blockScalarDiagonal, Matrix.det_fin_one]

theorem one_comm (g h : GL (Fin 1) R) : g * h = h * g := by
  apply Units.ext
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [Matrix.mul_apply, mul_comm]

theorem scalar_mul_rank_one (a b : Rˣ) : (blockScalarDiagonal 1 (a * b) : GL (Fin 1) R) = blockScalarDiagonal 1 a * blockScalarDiagonal 1 b := by
  apply Units.ext
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [blockScalarDiagonal, Matrix.mul_apply]
end

theorem exp_val (t : ℝ) : (dt (Matrix.isUnit_exp (((t : ℝ) : ℝ) • (single 0 0 1 : Matrix (Fin 1) (Fin 1) ℝ))).unit).val = Real.exp t := by
  have e1 : (t • (single 0 0 1 : Matrix (Fin 1) (Fin 1) ℝ)) = diagonal fun _ => t := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp
  show (Matrix.isUnit_exp _).unit.val.det = _
  rw [IsUnit.unit_spec, e1, Matrix.exp_diagonal, Matrix.det_fin_one, diagonal_apply_eq, Pi.exp_def, Real.exp_eq_exp_ℝ]

theorem der (z c : ℂ) : deriv (fun t : ℝ => exp (z * t) * c) 0 = z * c := by
  have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul z).cexp).mul_const c
  simp only [id, ofReal_zero, mul_zero, Complex.exp_zero, ofReal_one, mul_one, one_mul] at h
  exact h.deriv

theorem main : AdelicAnalysis.St_char → TotallyRealRankOneCharacter := by
  intro hch F _ _ _ _ A η hn
  obtain ⟨n, pos, φ, cusp⟩ := η
  simp only at hn
  subst hn
  obtain ⟨χ, hχ, hz, -⟩ := (hch F).1 ⟨1, pos, φ, cusp⟩
  simp only at hz
  have tr : ∀ τ (t : GL (Fin 1) ℝ) g, φ (g * jA A τ t) = χ (GeneralLinearGroup.det (jA A τ t)) * φ g := by
    intro τ t g
    have := hz (GeneralLinearGroup.det (jA A τ t)) g
    rw [← eq_scalar_det_rank_one] at this
    rw [one_comm, this]
  obtain ⟨g0, hg0⟩ : ∃ g0, φ g0 ≠ 0 := by
    by_contra h
    push Not at h
    exact cusp.ne (funext h)
  have cl : ∀ τ, ∃ x : CharacterEntry, (x.1 = 0 ∨ x.1 = 1) ∧ x.2.re = 0 ∧ ∀ t : ℝˣ, χ (GeneralLinearGroup.det (jA A τ (blockScalarDiagonal 1 t : GL (Fin 1) ℝ))) = ArchimedeanWhittaker.ch x t := by
    intro τ
    refine classify _ ?_ (fun a b => ?_) (fun a => hχ.abs _)
    · have e : (fun t : ℝˣ => χ (GeneralLinearGroup.det (jA A τ (blockScalarDiagonal 1 t : GL (Fin 1) ℝ)))) = fun t => φ (g0 * jA A τ (blockScalarDiagonal 1 t)) / φ g0 := by
        funext t
        rw [tr, mul_div_assoc, div_self hg0, mul_one]
      rw [e]
      exact (cusp.cont.comp (continuous_const.mul ((GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding A τ).comp (GeneralLinearForms.Proofs₂.IdeleCharacters.continuous_scalarBlock 1 1)))).div_const _
    · rw [scalar_mul_rank_one, map_mul, map_mul, map_mul]
  choose x hx0 hx1 hx2 using cl
  refine ⟨x, fun τ => ?_⟩
  have tr2 : ∀ (t : GL (Fin 1) ℝ) g, φ (g * jA A τ t) = ArchimedeanWhittaker.ch (x τ) (dt t) * φ g := by
    intro t g
    rw [tr, ← hx2, ← show t = blockScalarDiagonal 1 (dt t) from eq_scalar_det_rank_one t]
  have l1 : ∀ g, lie (jA A τ) (single 0 0 1) φ g = (x τ).2 * φ g := by
    intro g
    unfold lie
    have : (fun t : ℝ => φ (g * jA A τ (Matrix.isUnit_exp (((t : ℝ) : ℝ) • (single 0 0 1 : Matrix (Fin 1) (Fin 1) ℝ))).unit)) = fun t : ℝ => exp ((x τ).2 * t) * φ g := by
      funext t
      rw [tr2, ch_real_eq_sign_mul_exp, exp_val, if_pos (Real.exp_pos t), Real.log_exp, one_mul]
    exact (congrArg (fun f => deriv f 0) this).trans (der _ _)
  have l2 : ∀ g, lie (jA A τ) (0 : Matrix (Fin 1) (Fin 1) ℝ) φ g = 0 := by
    intro g
    unfold lie
    simp
  refine ⟨hx0 τ, hx1 τ, ?_, tr2⟩
  show InfAt (n := 1) (jA A τ) φ {(x τ).2}
  refine ⟨by simp, fun g => ⟨fun m => RealCharacterFormula (x τ) (m 0 0) * φ g, fun m hm => ?_, fun h => ?_⟩, fun u g => ?_⟩
  · have h0 : m 0 0 ≠ 0 := by simpa [Matrix.det_fin_one] using hm
    exact (((contDiffAt_realCharacterFormula (x τ) h0).comp m (contDiff_apply_apply ℝ ℝ (0 : Fin 1) (0 : Fin 1)).contDiffAt).mul contDiffAt_const).contDiffWithinAt
  · rw [tr2, ch_real_eq_sign_mul_exp]
    have : (dt h).val = h.val 0 0 := by show h.val.det = _; rw [Matrix.det_fin_one]
    rw [this]; rfl
  · simp [capelli, elementaryLieDerivative, l1, l2, List.finRange_succ]
    ring

end GeneralLinearForms.Proofs₂.QuadraticRealCharacter
