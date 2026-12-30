import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.BorelEquivariantFunctionals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MatrixDerivatives.Main

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.GeneralLinearSmoothnessCriterion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem contDiff_det_of_entries₇ {E m : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype m] [DecidableEq m] {M : E → Matrix m m 𝕜}
    (h : ∀ a b, ContDiff ℝ ∞ fun x => M x a b) : ContDiff ℝ ∞ fun x => (M x).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h _ _)

def inv (x : Mx n 𝕜) : Mx n 𝕜 := ((Matrix.of x)⁻¹ : Matrix (Fin n) (Fin n) 𝕜)

theorem contDiffOn_matrix_inv : ContDiffOn ℝ ∞ (inv : Mx n 𝕜 → Mx n 𝕜) (U n 𝕜) := by
  refine contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun c => ?_
  have e : (fun x : Mx n 𝕜 => inv x a c) = fun x => ((Matrix.of x).det)⁻¹ * (Matrix.of x).adjugate a c := by
    funext x
    show ((Matrix.of x)⁻¹ : Matrix (Fin n) (Fin n) 𝕜) a c = _
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [e]
  have hent : ∀ a b : Fin n, ContDiff ℝ ∞ fun x : Mx n 𝕜 => Matrix.of x a b := fun a b => contDiff_apply_apply ℝ 𝕜 a b
  refine ((contDiff_det_of_entries₇ hent).contDiffOn.inv fun x hx => hx).mul (ContDiff.contDiffOn ?_)
  simp only [Matrix.adjugate_apply]
  refine contDiff_det_of_entries₇ fun i j => ?_
  simp only [Matrix.updateRow_apply]
  by_cases h : i = c
  · simp only [h, if_true]; exact contDiff_const
  · simp only [h, if_false]; exact hent i j

def matrixMulLeftCLM : Mx n 𝕜 →L[ℝ] (Mx n 𝕜 →L[ℝ] Mx n 𝕜) := LinearMap.toContinuousLinearMap
  { toFun := fun A => mulL (Matrix.of A)
    map_add' := fun A B => ContinuousLinearMap.ext fun H => Matrix.add_mul (Matrix.of A) (Matrix.of B) (Matrix.of H)
    map_smul' := fun r A => ContinuousLinearMap.ext fun H => Matrix.smul_mul r (Matrix.of A) (Matrix.of H) }

def EntryRealPartCLM (a b : Fin n) : Mx n 𝕜 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
  { toFun := fun H => ((RCLike.re (H a b) : ℝ) : ℂ)
    map_add' := fun x y => by simp
    map_smul' := fun r x => by simp [RCLike.smul_re] }
def EntryImaginaryPart (a b : Fin n) : Mx n 𝕜 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
  { toFun := fun H => ((RCLike.im (H a b) : ℝ) : ℂ)
    map_add' := fun x y => by simp
    map_smul' := fun r x => by simp [RCLike.smul_im] }

theorem realPartEntry_apply (a b : Fin n) (H : Mx n 𝕜) : EntryRealPartCLM a b H = ((RCLike.re (H a b) : ℝ) : ℂ) := rfl
theorem IM_apply (a b : Fin n) (H : Mx n 𝕜) : EntryImaginaryPart a b H = ((RCLike.im (H a b) : ℝ) : ℂ) := rfl

def Lam (P Q : Fin n → Fin n → Mx n 𝕜 → ℂ) (x : Mx n 𝕜) : Mx n 𝕜 →L[ℝ] ℂ :=
  (∑ a, ∑ b, (P a b x • EntryRealPartCLM a b + Q a b x • EntryImaginaryPart a b)).comp ((matrixMulLeftCLM : Mx n 𝕜 →L[ℝ] (Mx n 𝕜 →L[ℝ] Mx n 𝕜)) (inv x))

theorem Lam_apply (P Q : Fin n → Fin n → Mx n 𝕜 → ℂ) (x H : Mx n 𝕜) :
    Lam P Q x H = ∑ a, ∑ b, (((RCLike.re (((Matrix.of x)⁻¹ * Matrix.of H : Matrix (Fin n) (Fin n) 𝕜) a b) : ℝ) : ℂ) * P a b x
      + ((RCLike.im (((Matrix.of x)⁻¹ * Matrix.of H : Matrix (Fin n) (Fin n) 𝕜) a b) : ℝ) : ℂ) * Q a b x) := by
  unfold Lam
  rw [ContinuousLinearMap.comp_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, realPartEntry_apply, IM_apply, smul_eq_mul, smul_eq_mul,
    mul_comm (P a b x), mul_comm (Q a b x)]
  rfl

theorem contDiffOn_derivative_of_partials {m : WithTop ℕ∞} (hm : m ≤ ∞) {P Q : Fin n → Fin n → Mx n 𝕜 → ℂ} (hP : ∀ a b, ContDiffOn ℝ m (P a b) (U n 𝕜))
    (hQ : ∀ a b, ContDiffOn ℝ m (Q a b) (U n 𝕜)) : ContDiffOn ℝ m (Lam P Q) (U n 𝕜) := by
  unfold Lam
  refine ContDiffOn.clm_comp ?_ ((matrixMulLeftCLM : Mx n 𝕜 →L[ℝ] (Mx n 𝕜 →L[ℝ] Mx n 𝕜)).contDiff.comp_contDiffOn (contDiffOn_matrix_inv.of_le hm))
  exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ((hP a b).smul contDiffOn_const).add ((hQ a b).smul contDiffOn_const)

theorem contDiffOn_of_hasFDerivAt_closed_family {ι : Type} (Φ : ι → Mx n 𝕜 → ℂ) (d : ι → Fin n × Fin n × Bool → ι)
    (hd : ∀ i, ∀ x ∈ U n 𝕜, HasFDerivAt (Φ i) (Lam (fun a b => Φ (d i (a, b, false))) (fun a b => Φ (d i (a, b, true))) x) x) (k : ℕ) :
    ∀ i, ContDiffOn ℝ k (Φ i) (U n 𝕜) := by
  induction k with
  | zero =>
    intro i
    exact contDiffOn_zero.2 fun x hx => (hd i x hx).continuousAt.continuousWithinAt
  | succ k ih =>
    intro i
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 from by push_cast; rfl, contDiffOn_succ_iff_fderiv_of_isOpen U_open]
    refine ⟨fun x hx => (hd i x hx).differentiableAt.differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
    exact (contDiffOn_derivative_of_partials (by exact_mod_cast le_top) (fun a b => ih _) (fun a b => ih _)).congr fun x hx => (hd i x hx).fderiv

end GeneralLinearForms.Proofs₂.GeneralLinearSmoothnessCriterion
