import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.CutoffFunctionConstruction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

def hh (t : ℝ) : ℝ := max 0 (min 1 t)
theorem hh_cont : Continuous hh := continuous_const.max (continuous_const.min continuous_id)
theorem cutoff_nonneg₂ (t : ℝ) : 0 ≤ hh t := le_max_left _ _
theorem cutoff_le_one₃ (t : ℝ) : hh t ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem cutoff_eq_zero_of_nonpos {t : ℝ} (h : t ≤ 0) : hh t = 0 := max_eq_left ((min_le_right _ _).trans h)
theorem cutoff_eq_one_of_one_le {t : ℝ} (h : 1 ≤ t) : hh t = 1 := by rw [hh, min_eq_left h]; exact max_eq_right zero_le_one

section
variable {K : Type} [NormedField K] {n : ℕ}

def mm (κ : GL (Fin n) K) (x : Mx n K) : Mx n K := of.symm (κ.val * of x)
def nn (x : Mx n K) (κ : GL (Fin n) K) : ℝ := ‖mm κ x‖
def NN (J : Subgroup (GL (Fin n) K)) (x : Mx n K) : ℝ := sSup (nn x '' (J : Set (GL (Fin n) K)))
def dd (x : Mx n K) : ℝ := ‖(of x).det‖
def rho (J : Subgroup (GL (Fin n) K)) (R : ℕ) (x : Mx n K) : ℂ := ((hh (R * dd x - 1) * hh (R - NN J x) : ℝ) : ℂ)

theorem continuous_matrixAction : Continuous fun p : Mx n K × GL (Fin n) K => mm p.2 p.1 := by
  have h1 : Continuous fun p : Mx n K × GL (Fin n) K => (p.2.val : Matrix (Fin n) (Fin n) K) := Units.continuous_val.comp continuous_snd
  have h2 : Continuous fun p : Mx n K × GL (Fin n) K => (of p.1 : Matrix (Fin n) (Fin n) K) := continuous_fst
  exact h1.matrix_mul h2

theorem nn_cont' : Continuous fun p : Mx n K × GL (Fin n) K => nn p.1 p.2 := by
  unfold nn; exact continuous_matrixAction.norm

theorem continuous_norm_matrixAction (x : Mx n K) : Continuous fun κ : GL (Fin n) K => nn x κ := by
  have h1 : Continuous fun κ : GL (Fin n) K => (κ.val : Matrix (Fin n) (Fin n) K) := Units.continuous_val
  have h2 : Continuous fun κ : GL (Fin n) K => mm κ x := h1.matrix_mul continuous_const
  unfold nn; exact h2.norm

theorem nn_cont : Continuous (Function.HasUncurry.uncurry (nn : Mx n K → GL (Fin n) K → ℝ)) := nn_cont'

theorem continuous_cutoffAux : Continuous (dd : Mx n K → ℝ) := by
  have h2 : Continuous fun p : Mx n K => (of p : Matrix (Fin n) (Fin n) K) := continuous_id
  exact h2.matrix_det.norm

theorem matrixAction_mul₂ (κ κ' : GL (Fin n) K) (x : Mx n K) : mm κ (mm κ' x) = mm (κ * κ') x := by
  simp only [mm, Equiv.apply_symm_apply, Units.val_mul, Matrix.mul_assoc]

theorem matrixAction_one₃ (x : Mx n K) : mm 1 x = x := by simp [mm]

variable {J : Subgroup (GL (Fin n) K)}

theorem continuous_orbitSupNorm (hJ : IsCompact (J : Set (GL (Fin n) K))) : Continuous (NN J) := hJ.continuous_sSup nn_cont

theorem norm_le_orbitSupNorm (hJ : IsCompact (J : Set (GL (Fin n) K))) (x : Mx n K) : ‖x‖ ≤ NN J x := by
  have hc : Continuous fun κ : GL (Fin n) K => nn x κ := continuous_norm_matrixAction x
  refine le_csSup (hJ.image hc).bddAbove ⟨1, J.one_mem, ?_⟩
  rw [nn, matrixAction_one₃]

theorem orbitSupNorm_matrixAction {κ : GL (Fin n) K} (hκ : κ ∈ J) (x : Mx n K) : NN J (mm κ x) = NN J x := by
  unfold NN
  congr 1
  ext t
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g * κ, J.mul_mem hg hκ, by simp only [nn, matrixAction_mul₂]⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g * κ⁻¹, J.mul_mem hg (J.inv_mem hκ), by simp only [nn, matrixAction_mul₂, inv_mul_cancel_right]⟩

theorem cutoffAux_mul_of_norm_det_eq_one {κ : GL (Fin n) K} (hκ : ‖κ.val.det‖ = 1) (x : Mx n K) : dd (mm κ x) = dd x := by
  simp only [dd, mm, Equiv.apply_symm_apply, Matrix.det_mul, norm_mul, hκ, one_mul]

theorem rho_cont (hJ : IsCompact (J : Set (GL (Fin n) K))) (R : ℕ) : Continuous (rho J R) := by
  refine continuous_ofReal.comp (Continuous.mul ?_ ?_)
  · exact hh_cont.comp ((continuous_const.mul continuous_cutoffAux).sub continuous_const)
  · exact hh_cont.comp (continuous_const.sub (continuous_orbitSupNorm hJ))

theorem rho_norm (R : ℕ) (x : Mx n K) : ‖rho J R x‖ ≤ 1 := by
  rw [rho, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (cutoff_nonneg₂ _) (cutoff_nonneg₂ _))]
  exact mul_le_one₀ (cutoff_le_one₃ _) (cutoff_nonneg₂ _) (cutoff_le_one₃ _)

theorem rho_cpt [ProperSpace K] (hJ : IsCompact (J : Set (GL (Fin n) K))) (R : ℕ) : Cpt (rho J R) := by
  refine ⟨rho_cont hJ R, HasCompactSupport.intro (isCompact_closedBall (0 : Mx n K) R) fun x hx => ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    rw [rho, cutoff_eq_zero_of_nonpos (t := R - NN J x) (by linarith [norm_le_orbitSupNorm hJ x]), mul_zero, ofReal_zero]
  · have hcl : IsClosed {x : Mx n K | 1 ≤ R * dd x} := isClosed_le continuous_const (continuous_const.mul continuous_cutoffAux)
    have hs : Function.support (rho J R) ⊆ {x : Mx n K | 1 ≤ R * dd x} := by
      intro x hx
      by_contra hc
      rw [Set.mem_ofPred_eq, not_le] at hc
      exact hx (by rw [rho, cutoff_eq_zero_of_nonpos (t := R * dd x - 1) (by linarith), zero_mul, ofReal_zero])
    intro x hx
    have h1 : 1 ≤ R * dd x := closure_minimal hs hcl hx
    rw [Set.mem_ofPred_eq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    rw [dd, h0, norm_zero, mul_zero] at h1
    linarith

theorem rho_one (x : Mx n K) (hx : IsUnit (of x)) : ∀ᶠ R : ℕ in atTop, rho J R x = 1 := by
  have hd : 0 < dd x := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hx
    exact norm_pos_iff.2 hx
  filter_upwards [eventually_ge_atTop ⌈NN J x + 1⌉₊, eventually_ge_atTop ⌈2 / dd x⌉₊] with R h1 h2
  have h1' : NN J x + 1 ≤ R := Nat.ceil_le.1 h1
  have h2' : 2 / dd x ≤ R := Nat.ceil_le.1 h2
  rw [div_le_iff₀ hd] at h2'
  rw [rho, cutoff_eq_one_of_one_le (by linarith), cutoff_eq_one_of_one_le (by linarith), mul_one, ofReal_one]
end

theorem main : St_nu → St_cut := by
  intro _ K _ _ _ _ μ Kp Ts hL n
  have hJ := (hL.cpt n).1
  refine ⟨rho (Kp n), fun R => ⟨rho_cpt hJ R, rho_norm R, fun κ hκ => ?_⟩, rho_one⟩
  funext x
  change rho (Kp n) R (mm κ x) = rho (Kp n) R x
  rw [rho, rho, orbitSupNorm_matrixAction hκ, cutoffAux_mul_of_norm_det_eq_one ((hL.cpt n).2 κ hκ).2.1]

end GeneralLinearForms.GodementJacquet.CutoffFunctionConstruction
