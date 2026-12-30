import Gln.AutomorphicForms.GeneralLinear.DeterminantOperators.DerivativeLemmas

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeterminantOperatorSmoothness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.DeterminantOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def P (v w : E) (d : ℂ) (b : E → ℂ) (x : E) : ℂ := (fderiv ℝ b x v - I * fderiv ℝ b x w) / d

theorem contDiff_fderiv_top {b : E → ℂ} (h : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (fderiv ℝ b) :=
  h.fderiv_right (by simp)

theorem contDiff_fderiv_apply₃ {b : E → ℂ} (h : ContDiff ℝ ∞ b) (v : E) : ContDiff ℝ ∞ (fun x => fderiv ℝ b x v) :=
  (contDiff_fderiv_top h).clm_apply contDiff_const

theorem contDiff_differentialOperator {b : E → ℂ} (h : ContDiff ℝ ∞ b) (v w : E) (d : ℂ) : ContDiff ℝ ∞ (P v w d b) :=
  ((contDiff_fderiv_apply₃ h v).sub (contDiff_const.mul (contDiff_fderiv_apply₃ h w))).div_const d

theorem P_supp (b : E → ℂ) (v w : E) (d : ℂ) : tsupport (P v w d b) ⊆ tsupport b := by
  refine subset_trans (closure_mono ?_) (tsupport_fderiv_subset ℝ (f := b))
  intro x hx
  by_contra h0
  have h1 : fderiv ℝ b x = 0 := by simpa using h0
  exact hx (by simp [P, h1])

theorem D_comm {b : E → ℂ} (h : ContDiff ℝ ∞ b) (v w x : E) :
    fderiv ℝ (fun y => fderiv ℝ b y w) x v = fderiv ℝ (fun y => fderiv ℝ b y v) x w := by
  have hs := (h.contDiffAt (x := x)).isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
  have hd : DifferentiableAt ℝ (fderiv ℝ b) x := ((contDiff_fderiv_top h).differentiable (by simp)) x
  have key : ∀ v w : E, fderiv ℝ (fun y => fderiv ℝ b y w) x v = fderiv ℝ (fderiv ℝ b) x v w := by
    intro v w
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  rw [key, key]; exact hs v w

theorem D_P {b : E → ℂ} (h : ContDiff ℝ ∞ b) (v w u : E) (d : ℂ) (x : E) :
    fderiv ℝ (P v w d b) x u = (fderiv ℝ (fun y => fderiv ℝ b y v) x u - I * fderiv ℝ (fun y => fderiv ℝ b y w) x u) / d := by
  have h1 : ∀ v, DifferentiableAt ℝ (fun y => fderiv ℝ b y v) x := fun v => ((contDiff_fderiv_apply₃ h v).differentiable (by simp)) x
  have h2 := (((h1 v).hasFDerivAt.sub ((h1 w).hasFDerivAt.const_mul I)).mul_const d⁻¹)
  have e : P v w d b = fun y => (fderiv ℝ b y v - I * fderiv ℝ b y w) * d⁻¹ := by
    funext y; simp [P, div_eq_mul_inv]
  rw [e, HasFDerivAt.fderiv (f := fun y => (fderiv ℝ b y v - I * fderiv ℝ b y w) * d⁻¹) h2]
  simp [div_eq_mul_inv, mul_comm]

theorem P_comm {b : E → ℂ} (h : ContDiff ℝ ∞ b) (v w v' w' : E) (d d' : ℂ) :
    P v w d (P v' w' d' b) = P v' w' d' (P v w d b) := by
  funext x
  simp only [P]
  rw [D_P h, D_P h, D_P h, D_P h, D_comm h v v', D_comm h v w', D_comm h w v', D_comm h w w']
  ring

theorem P_add {b b' : E → ℂ} (h : ContDiff ℝ ∞ b) (h' : ContDiff ℝ ∞ b') (v w : E) (d : ℂ) :
    P v w d (fun x => b x + b' x) = fun x => P v w d b x + P v w d b' x := by
  funext x
  simp only [P]
  rw [fderiv_fun_add ((h.differentiable (by simp)) x) ((h'.differentiable (by simp)) x)]
  simp; ring

theorem P_smul {b : E → ℂ} (h : ContDiff ℝ ∞ b) (v w : E) (d c : ℂ) :
    P v w d (fun x => c * b x) = fun x => c * P v w d b x := by
  funext x
  simp only [P]
  rw [fderiv_const_mul ((h.differentiable (by simp)) x)]
  simp; ring

theorem main : PartialDerivativeSmoothCommute := by
  intro k _ _ m σ p b h
  exact ⟨contDiff_differentialOperator h _ _ _, P_supp b _ _ _, fun σ' p' => P_comm h _ _ _ _ _ _,
    fun b' h' => P_add h h' _ _ _, fun c => P_smul h _ _ _ c⟩

end GeneralLinearForms.Proofs₂.DeterminantOperatorSmoothness
