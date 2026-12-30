import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.DerivativesOfTranslates

open Filter Complex MeasureTheory Topology
open scoped ENNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothVectorIntegrals

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

def be (a : Rˣ) : ℝ := 1 + ‖(a : R)‖ + ‖((a⁻¹ : Rˣ) : R)‖

theorem one_le_be (a : Rˣ) : 1 ≤ be a := by unfold be; linarith [norm_nonneg (a : R), norm_nonneg ((a⁻¹ : Rˣ) : R)]
theorem norm_val_le_unitSize (a : Rˣ) : ‖(a : R)‖ ≤ be a := by unfold be; linarith [norm_nonneg (a : R), norm_nonneg ((a⁻¹ : Rˣ) : R)]
theorem norm_inv_le_unitSize (a : Rˣ) : ‖((a⁻¹ : Rˣ) : R)‖ ≤ be a := by unfold be; linarith [norm_nonneg (a : R), norm_nonneg ((a⁻¹ : Rˣ) : R)]

theorem unitSize_mul_le (a b : Rˣ) : be (a * b) ≤ be a * be b := by
  unfold be
  have h1 : ‖((a * b : Rˣ) : R)‖ ≤ ‖(a : R)‖ * ‖(b : R)‖ := by rw [Units.val_mul]; exact norm_mul_le _ _
  have h2 : ‖(((a * b)⁻¹ : Rˣ) : R)‖ ≤ ‖((b⁻¹ : Rˣ) : R)‖ * ‖((a⁻¹ : Rˣ) : R)‖ := by rw [mul_inv_rev, Units.val_mul]; exact norm_mul_le _ _
  have p1 := norm_nonneg (a : R)
  have p2 := norm_nonneg (b : R)
  have p3 := norm_nonneg ((a⁻¹ : Rˣ) : R)
  have p4 := norm_nonneg ((b⁻¹ : Rˣ) : R)
  nlinarith [mul_nonneg p1 p4, mul_nonneg p3 p2, mul_nonneg p1 p2, mul_nonneg p3 p4]

theorem continuous_unitSize : Continuous (be : Rˣ → ℝ) := by
  unfold be
  exact (continuous_const.add Units.continuous_val.norm).add (Units.continuous_val.comp continuous_inv).norm

structure Eqv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (Ψ : R → W) : Prop where
  cd : ContDiffOn ℝ ∞ Ψ {m | IsUnit m}
  eq : ∃ (σ : Rˣ → W →L[ℝ] W) (s : ℕ), (∀ a, ‖σ a‖ ≤ be a ^ s) ∧ ∀ a b : Rˣ, Ψ ((a * b : Rˣ) : R) = σ a (Ψ b)

variable {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

theorem Eqv.bd {Ψ : R → W} (h : Eqv Ψ) : ∃ (K : ℝ) (s : ℕ), 0 ≤ K ∧ ∀ u : Rˣ, ‖Ψ u‖ ≤ K * be u ^ s := by
  obtain ⟨σ, s, h1, h2⟩ := h.eq
  refine ⟨‖Ψ 1‖, s, norm_nonneg _, fun u => ?_⟩
  have := h2 u 1
  rw [mul_one, Units.val_one] at this
  rw [this, mul_comm]
  exact ((σ u).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h1 u) (norm_nonneg _))

theorem Eqv.da {Ψ : R → W} (h : Eqv Ψ) (u : Rˣ) : DifferentiableAt ℝ Ψ u :=
  (h.cd.contDiffAt (Units.isOpen.mem_nhds u.isUnit)).differentiableAt (by simp)

def ComposeMulOperator (X : R) (T : W' →L[ℝ] W) : (R →L[ℝ] W') →L[ℝ] (R →L[ℝ] W) :=
  (ContinuousLinearMap.compL ℝ R W' W T) ∘L ((ContinuousLinearMap.compL ℝ R R W').flip ((ContinuousLinearMap.mul ℝ R).flip X))
def Tq (X : R) (T : W' →L[ℝ] W) : (R →L[ℝ] W') →L[ℝ] (R →L[ℝ] W) :=
  (ContinuousLinearMap.compL ℝ R W' W T) ∘L ((ContinuousLinearMap.compL ℝ R R W').flip (ContinuousLinearMap.mul ℝ R X))

theorem Tp_eq_comp_mul_flip (X : R) (T : W' →L[ℝ] W) (D : R →L[ℝ] W') : ComposeMulOperator X T D = T ∘L D ∘L ((ContinuousLinearMap.mul ℝ R).flip X) := rfl
theorem compMulLeft_apply (X : R) (T : W' →L[ℝ] W) (D : R →L[ℝ] W') : Tq X T D = T ∘L D ∘L (ContinuousLinearMap.mul ℝ R X) := rfl

theorem norm_Tp_le (X : R) (T : W' →L[ℝ] W) : ‖ComposeMulOperator X T‖ ≤ ‖T‖ * ‖X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun D => ?_
  rw [Tp_eq_comp_mul_flip]
  have h3 : ‖(ContinuousLinearMap.mul ℝ R).flip X‖ ≤ ‖X‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
    simpa [mul_comm] using norm_mul_le y X
  calc _ ≤ ‖T‖ * ‖D ∘L ((ContinuousLinearMap.mul ℝ R).flip X)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖T‖ * (‖D‖ * ‖X‖) := by gcongr; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
    _ = _ := by ring

theorem norm_Tq_le (X : R) (T : W' →L[ℝ] W) : ‖Tq X T‖ ≤ ‖T‖ * ‖X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun D => ?_
  rw [compMulLeft_apply]
  have h3 : ‖ContinuousLinearMap.mul ℝ R X‖ ≤ ‖X‖ := ContinuousLinearMap.opNorm_mul_apply_le _ _ _
  calc _ ≤ ‖T‖ * ‖D ∘L (ContinuousLinearMap.mul ℝ R X)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖T‖ * (‖D‖ * ‖X‖) := by gcongr; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
    _ = _ := by ring

theorem Eqv.fd {Ψ : R → W} (h : Eqv Ψ) : Eqv (fderiv ℝ Ψ) := by
  refine ⟨h.cd.fderiv_of_isOpen Units.isOpen (by simp), ?_⟩
  obtain ⟨σ, s, h1, h2⟩ := h.eq
  refine ⟨fun a => Tq ((a⁻¹ : Rˣ) : R) (σ a), s + 1, fun a => ?_, fun a b => ?_⟩
  · refine (norm_Tq_le _ _).trans ?_
    rw [pow_succ]
    exact mul_le_mul (h1 a) (norm_inv_le_unitSize a) (norm_nonneg _) (pow_nonneg (by linarith [one_le_be a]) _)
  · have e1 : HasFDerivAt (fun m : R => Ψ ((a : R) * m)) (fderiv ℝ Ψ ((a * b : Rˣ) : R) ∘L ContinuousLinearMap.mul ℝ R a) b := by
      have := (h.da (a * b)).hasFDerivAt
      rw [Units.val_mul] at this ⊢
      exact this.comp (b : R) (ContinuousLinearMap.mul ℝ R (a : R)).hasFDerivAt
    have e2 : HasFDerivAt (fun m : R => Ψ ((a : R) * m)) (σ a ∘L fderiv ℝ Ψ b) b := by
      have := (σ a).hasFDerivAt.comp (b : R) (h.da b).hasFDerivAt
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [Units.isOpen.mem_nhds b.isUnit] with m hm
      obtain ⟨c, rfl⟩ := hm
      rw [← Units.val_mul, h2]; rfl
    have e3 := e1.unique e2
    rw [compMulLeft_apply, ← ContinuousLinearMap.comp_assoc, ← e3]
    ext y
    simp

end GeneralLinearForms.Proofs₂.SmoothVectorIntegrals
