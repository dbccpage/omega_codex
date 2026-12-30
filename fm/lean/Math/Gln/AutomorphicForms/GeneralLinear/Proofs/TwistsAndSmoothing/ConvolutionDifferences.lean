import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndSmoothing.IdentityNeighbourhood

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionSmoothingProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.TwistsAndSmoothing GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {β : Matrix (Fin n) (Fin n) (EE k) → ℂ}

theorem w_cont (hβ : Continuous β) : Continuous fun y : GL (Fin n) (EE k) => β y.val := hβ.comp Units.continuous_val
theorem w_supp (hr : ∀ Y, 1 / 4 < ‖Y - 1‖ → β Y = 0) : HasCompactSupport fun y : GL (Fin n) (EE k) => β y.val :=
  HasCompactSupport.intro (kc (r := 1 / 4) (by norm_num)) fun y hy => hr _ (not_le.1 hy)

theorem diff [AdeleTopologyProperties k] (C : AdelicGLComponentProperties k n) (hβ : ContDiff ℝ ∞ β) (hsβ : HasCompactSupport β) (hr : ∀ Y, 1 / 4 < ‖Y - 1‖ → β Y = 0)
    {φ : G k n → ℂ} (hφ : Continuous φ) (N : ℕ) :
    ∃ Cc : ℝ, ∀ g (B : ℝ) (c : GL (Fin n) (EE k)), (∀ y ∈ InvertibleBallAtOne k n (1 / 2), ‖φ (g * jE y)‖ ≤ B) →
      (c.val - 1) * (c.val - 1) = 0 → N * ‖c.val - 1‖ ≤ ep k n →
      ‖∑ j ∈ Finset.range (N + 1), (-1) ^ j * (N.choose j : ℂ) * cv Measure.haar (fun y => β y.val) φ (g * jE (c ^ j))‖ ≤
        Cc * B * ‖c.val - 1‖ ^ N := by
  obtain ⟨Cβ, C0, hC⟩ := fd_sum β hβ hsβ N
  have hw := w_cont hβ.continuous
  have hs := w_supp hr
  refine ⟨(Measure.haar : Measure (GL (Fin n) (EE k))).real (InvertibleBallAtOne k n (1 / 2)) *
    (Cβ * (‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 1 / 2) ^ N), fun g B c hB hX hN => ?_⟩
  set X := c.val - 1 with hXd
  let F : ℕ → GL (Fin n) (EE k) → ℂ := fun j y => φ (g * jE y) * β ((1 - j • X) * y.val)
  have e : ∀ j, (fun y => φ (g * jE (c ^ j) * jE ((c ^ j)⁻¹ * y)) * β (((c ^ j)⁻¹ * y : GL (Fin n) (EE k))).val) = F j :=
    fun j => funext fun y => by rw [mul_assoc, ← map_mul, mul_inv_cancel_left, pw c y hX j]
  have iF : ∀ j, Integrable (F j) Measure.haar := fun j =>
    e j ▸ (itg Measure.haar C hw hs hφ (g * jE (c ^ j))).comp_mul_left (c ^ j)⁻¹
  have s1 : ∀ j, cv Measure.haar (fun y => β y.val) φ (g * jE (c ^ j)) = ∫ y, F j y ∂Measure.haar := fun j => by
    rw [← e j, cv]
    exact (integral_mul_left_eq_self (fun y => φ (g * jE (c ^ j) * jE y) * β y.val) (c ^ j)⁻¹).symm
  simp only [s1, ← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => (iF j).const_mul _]
  have G : ∀ y, ∑ j ∈ Finset.range (N + 1), (-1) ^ j * (N.choose j : ℂ) * F j y =
      φ (g * jE y) * ∑ j ∈ Finset.range (N + 1), (-1) ^ j * (N.choose j : ℂ) * β (y.val + j • (-(X * y.val))) := fun y => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (1 - j • X) * y.val = y.val + j • (-(X * y.val)) := by
      rw [sub_mul, one_mul, smul_mul_assoc, smul_neg, sub_eq_add_neg]
    simp only [F, this]
    ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := InvertibleBallAtOne k n (1 / 2)) fun y hy => ?_]
  · refine (norm_setIntegral_le_of_norm_le_const
      (C := B * (Cβ * (‖X‖ * (‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 1 / 2)) ^ N))
      (kc (by norm_num)).measure_lt_top fun y hy => ?_).trans (le_of_eq ?_)
    · rw [G, norm_mul]
      have hB' := hB y hy
      refine mul_le_mul hB' ((hC _ _).trans ?_) (norm_nonneg _) ((norm_nonneg _).trans hB')
      have h1 : ‖y.val‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 1 / 2 := by
        rw [← add_sub_cancel 1 y.val]
        exact (norm_add_le _ _).trans (add_le_add_right hy _)
      have h2 : ‖-(X * y.val)‖ ≤ ‖X‖ * (‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 1 / 2) := by
        rw [norm_neg]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 N) C0
    · rw [mul_pow]; ring
  · refine Finset.sum_eq_zero fun j hj => ?_
    simp only [F]
    rw [hr _ (far hX (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hN (not_le.1 hy))]
    simp

end GeneralLinearForms.Proofs₂.ConvolutionSmoothingProof
