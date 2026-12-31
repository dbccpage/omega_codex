import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Continuation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Majorants.PolynomialIntegrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerFunctions.Dual
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.SquareIntegrals.LeftInequalities

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LeftSquareIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {r : ℕ}

theorem unitary_sg (n : ℕ) : IsUnitaryGL (sg n : GL (Fin n) ℝ) := by
  unfold IsUnitaryGL sg pm
  simp only [conjTranspose_submatrix, conjTranspose_one]
  rw [submatrix_mul_equiv]; simp

theorem unitary_pow₂ (hiw : ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂) {n : ℕ} (o : GL (Fin n) ℝ) (ho : IsUnitaryGL o) (k : ℕ) : IsUnitaryGL (o ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact (hiw ℝ n).2.1
  | succ k ih => rw [pow_succ]; exact ((hiw ℝ n).2.2.1 _ ih).2.2.2 o ho

def D1 (h : GL (Fin r) ℝ) (Y : Fin r → Fin (r + 1 - r - 1) → ℝ) : GL (Fin (r + 1)) ℝ := sg (r + 1) ^ r * hY h Y * (sg (r + 1) ^ r)⁻¹

variable (hx : BlockMatrixCyclicConjugation) (h : GL (Fin r) ℝ) (Y : Fin r → Fin (r + 1 - r - 1) → ℝ)
include hx

theorem D1_00 : (D1 h Y).val 0 0 = 1 := by
  rw [D1, hx ℝ (r + 1) r (by omega) h Y 0 0]; simp
theorem D1_0s (j : Fin r) : (D1 h Y).val 0 j.succ = 0 := by
  rw [D1, hx ℝ (r + 1) r (by omega) h Y 0 j.succ]; simp [Fin.ext_iff]
theorem D1_s0 (i : Fin r) : (D1 h Y).val i.succ 0 = 0 := by
  rw [D1, hx ℝ (r + 1) r (by omega) h Y i.succ 0]; simp
theorem D1_succ_succ (i j : Fin r) : (D1 h Y).val i.succ j.succ = h.val i j := by
  rw [D1, hx ℝ (r + 1) r (by omega) h Y i.succ j.succ, dif_pos (by simp), dif_pos (by simp)]
  exact congrArg₂ h.val (Fin.ext (by simp only [Fin.val_succ]; omega)) (Fin.ext (by simp only [Fin.val_succ]; omega))

theorem D1_mul (T : Fin r → ℝˣ) (o : GL (Fin r) ℝ) : D1 (dg T * o) Y = dg (Fin.cons 1 T : Fin (r + 1) → ℝˣ) * D1 o Y := by
  refine Units.ext ?_
  ext a b
  rw [Units.val_mul]
  have e : (dg (Fin.cons 1 T : Fin (r + 1) → ℝˣ)).val = diagonal fun i => ((Fin.cons 1 T : Fin (r + 1) → ℝˣ) i : ℝ) := rfl
  rw [e, diagonal_mul]
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · simp [D1_00 hx]
  · simp [D1_0s hx]
  · simp [D1_s0 hx]
  · have e2 : (dg T).val = diagonal fun i => (T i : ℝ) := rfl
    simp [D1_succ_succ hx, e2, diagonal_mul]

theorem unitary_D1 (o : GL (Fin r) ℝ) (ho : IsUnitaryGL o) : IsUnitaryGL (D1 o Y) := by
  unfold IsUnitaryGL at ho ⊢
  ext a b
  rw [mul_apply, Fin.sum_univ_succ]
  simp only [conjTranspose_apply]
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · simp [D1_00 hx, D1_0s hx]
  · simp [D1_00 hx, D1_0s hx, D1_s0 hx, Fin.ext_iff]
  · simp [D1_00 hx, D1_0s hx, D1_s0 hx, Fin.ext_iff]
  · have := congrFun (congrFun ho i) j
    rw [mul_apply] at this
    simp only [conjTranspose_apply] at this
    simp only [D1_succ_succ hx, D1_s0 hx, this]
    simp [one_apply]

theorem gW (hiw : ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂) (T : Fin r → ℝˣ) (o : GL (Fin r) ℝ) (ho : IsUnitaryGL o) :
    ∃ κ : GL (Fin (r + 1)) ℝ, IsUnitaryGL κ ∧ sg (r + 1) ^ r * hY (dg T * o) Y = 1 * dg (Fin.cons 1 T : Fin (r + 1) → ℝˣ) * κ := by
  refine ⟨D1 o Y * sg (r + 1) ^ r, ((hiw ℝ (r + 1)).2.2.1 _ (unitary_D1 hx Y o ho)).2.2.2 _ (unitary_pow₂ hiw _ (unitary_sg _) r), ?_⟩
  rw [one_mul, ← mul_assoc, ← D1_mul hx]
  simp [D1]

omit hx

theorem integral_matrixMeasure_of_eq_zero (μ : Measure ℝ) (r l : ℕ) (hl : l = 0) (Φ : (Fin r → Fin l → ℝ) → ℂ) : ∫ Y, Φ Y ∂muM μ r l = Φ 0 := by
  subst hl
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 => μ) := by rw [Measure.pi_of_empty]; infer_instance
  unfold muM
  rw [show Φ = fun _ => Φ 0 from funext fun Y => congrArg Φ (Subsingleton.elim _ _)]
  simp

theorem longWeyl_transposeInverse_involutive (x : GL (Fin r) ℝ) : wl r * transposeInverse₃ (wl r * transposeInverse₃ x) = x := by
  rw [LongWeylElement.invTranspose_mul₁₁, LongWeylElement.tinv_wl_eq_wl, LongWeylElement.invTranspose_invTranspose₉, ← mul_assoc, LongWeylElement.longWeylElement_mul_self, one_mul]

theorem det_wt (x : GL (Fin r) ℝ) : ‖(wl r * transposeInverse₃ x).val.det‖ = ‖x.val.det‖⁻¹ := by
  rw [Units.val_mul, det_mul, norm_mul, LeftMajorant.norm_det_eq_one_of_unitary _ TransposeInverseDuality.unitary_longWeylElement, one_mul]
  have e : (transposeInverse₃ x).val = x.invᵀ := rfl
  have h1 : x.val.det * x.inv.det = 1 := by rw [← det_mul, x.val_inv, det_one]
  rw [e, det_transpose, eq_inv_of_mul_eq_one_right h1, norm_inv]

theorem lastRow_le (hiw : ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂) (T : Fin r → ℝˣ) (o : GL (Fin r) ℝ) (ho : IsUnitaryGL o) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ∀ j, ‖(T j).val‖⁻¹ ≤ ρ) :
    ‖ArchimedeanWhittaker.lastRow₃ (wl r * transposeInverse₃ (dg T * o))‖ ≤ ρ := by
  refine (pi_norm_le_iff_of_nonneg hρ0).2 fun b => ?_
  unfold ArchimedeanWhittaker.lastRow₃
  have key : ∀ a : Fin r, ‖(wl r * transposeInverse₃ (dg T * o)).val a b‖ ≤ ρ := fun a => by
    rw [Units.val_mul, LongWeylElement.longElement_mul_apply]
    have e : (transposeInverse₃ (dg T * o)).val = ((dg T * o)⁻¹).valᵀ := rfl
    have e2 : ((dg T)⁻¹).val = diagonal fun i => ((T i)⁻¹ : ℝˣ).val := rfl
    rw [e, transpose_apply, _root_.mul_inv_rev, Units.val_mul, e2, mul_diagonal, norm_mul]
    have b1 : ‖(o⁻¹).val b (Fin.rev a)‖ ≤ 1 := (((hiw ℝ r).2.2.1 o ho).1 b (Fin.rev a)).2
    have b2 := hρ (Fin.rev a)
    rw [Units.val_inv_eq_inv_val, norm_inv]
    calc _ ≤ 1 * ‖(T (Fin.rev a)).val‖⁻¹ := mul_le_mul_of_nonneg_right b1 (by positivity)
      _ ≤ ρ := by rw [one_mul]; exact b2
  have hr : 0 < r := b.pos
  rw [Finset.sum_eq_single (⟨r - 1, by omega⟩ : Fin r)]
  · rw [if_pos (by simp; omega)]; exact key _
  · intro a _ ha
    rw [if_neg]
    intro h; apply ha; exact Fin.ext (by simp; omega)
  · intro h; exact absurd (mem_univ _) h

end GeneralLinearForms.Proofs₂.LeftSquareIntegral
