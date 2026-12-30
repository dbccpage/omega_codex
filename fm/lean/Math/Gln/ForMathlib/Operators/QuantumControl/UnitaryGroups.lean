import Gln.ForMathlib.Operators.QuantumControl.Defs
import Gln.ForMathlib.Analysis.WeylIntegration.Spectral

open Set NormedSpace Matrix
open Complex (I)

namespace Science.QuantumControl

section
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem exp_conj_diagonal (g : unitaryGroup n ℂ) (d : n → ℂ) :
    exp ((g : Matrix n n ℂ) * diagonal d * star (g : Matrix n n ℂ)) =
      g * diagonal (fun i => Complex.exp (d i)) * star (g : Matrix n n ℂ) := by
  have := Matrix.exp_units_conj (Unitary.toUnits g) (diagonal d)
  rw [exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ] at this
  exact this

private theorem trace_conj (g : unitaryGroup n ℂ) (d : n → ℂ) :
    ((g : Matrix n n ℂ) * diagonal d * star (g : Matrix n n ℂ)).trace =
      ∑ i, d i := by
  rw [trace_mul_cycle, g.2.1, one_mul, trace_diagonal]

private theorem det_conj' (g : unitaryGroup n ℂ) (d : n → ℂ) :
    ((g : Matrix n n ℂ) * diagonal d * star (g : Matrix n n ℂ)).det =
      ∏ i, d i := by
  rw [det_mul_comm, ← mul_assoc, g.2.1, one_mul, det_diagonal]

theorem det_exp_smul {K : Matrix n n ℂ} (hK : K.IsHermitian) (c : ℂ) :
    (exp (c • K)).det = Complex.exp (c * K.trace) := by
  rw [hK.spectral_theorem, Unitary.conjStarAlgAut_apply, trace_conj, ← smul_mul_assoc, ← mul_smul_comm,
    ← diagonal_smul, exp_conj_diagonal, det_conj', Finset.mul_sum, Complex.exp_sum]
  rfl

end

variable {n : ℕ}

open scoped Matrix.Norms.L2Operator in
theorem mem_lieAlgebraOf_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} :
    X ∈ lieAlgebraOf (unitaryGroup n ℂ) ↔ ∃ K : Matrix _ _ ℂ, K.IsHermitian ∧ X = -I • K := by
  constructor
  · intro h
    have d := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
    have := (d.star.fun_mul d).unique ((hasDerivAt_const 0 1).congr_of_eventuallyEq
      (.of_forall fun t => (h t).1))
    refine ⟨I • X, ?_, by simp [smul_smul]⟩
    rw [IsHermitian, conjTranspose_smul, ← star_eq_conjTranspose,
      show star X = -X by simpa [add_eq_zero_iff_eq_neg] using this]
    simp
  · rintro ⟨K, hK, rfl⟩ t
    let _ : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
    exact exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem t (by
      simp [skewAdjoint.mem_iff, star_eq_conjTranspose, hK.eq]))

theorem mem_lieAlgebraOf_specialUnitaryGroup {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ lieAlgebraOf (specialUnitaryGroup (Fin n) ℂ) ↔
      ∃ K : Matrix _ _ ℂ, K.IsHermitian ∧ K.trace = 0 ∧ X = -I • K := by
  have det {K : Matrix (Fin n) (Fin n) ℂ} (hK : K.IsHermitian) (t : ℝ) :
      (exp (t • -I • K)).det = Complex.exp (t * (-I * K.trace)) := by
    rw [← Complex.coe_smul, smul_smul, det_exp_smul hK, mul_assoc]
  constructor
  · intro h
    obtain ⟨K, hK, rfl⟩ := mem_lieAlgebraOf_unitaryGroup.1 fun t =>
      (mem_specialUnitaryGroup_iff.1 (h t)).1
    refine ⟨K, hK, ?_, rfl⟩
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (-I * K.trace)).cexp.unique
      ((hasDerivAt_const 0 1).congr_of_eventuallyEq (.of_forall fun t =>
        (det hK t).symm.trans (mem_specialUnitaryGroup_iff.1 (h t)).2))
  · rintro ⟨K, hK, tr, rfl⟩ t
    exact mem_specialUnitaryGroup_iff.2 ⟨mem_lieAlgebraOf_unitaryGroup.2 ⟨K, hK, rfl⟩ t,
      by simp [-smul_neg, -neg_smul, det hK, tr]⟩

private theorem isHermitian_conj (g : unitaryGroup (Fin n) ℂ) (θ : Fin n → ℝ) :
    ((g : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i => (θ i : ℂ)) *
      star (g : Matrix (Fin n) (Fin n) ℂ)).IsHermitian :=
  isHermitian_mul_mul_conjTranspose _ (isHermitian_diagonal_of_self_adjoint _ (by
    ext i
    simp))

theorem exists_exp_eq {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ unitaryGroup (Fin n) ℂ) :
    ∃ K : Matrix _ _ ℂ, K.IsHermitian ∧ (U.det = 1 → K.trace = 0) ∧ exp (-I • K) = U := by
  obtain ⟨g, z, h⟩ := WeylIntegration.exists_conj_diagU ⟨U, hU⟩
  replace h : U = g * diagonal (fun i => (z i : ℂ)) * star (g : Matrix (Fin n) (Fin n) ℂ) :=
    congrArg Subtype.val h
  obtain ⟨θ, h₁, h₂⟩ : ∃ θ : Fin n → ℝ, (∀ i, Complex.exp (-I * θ i) = z i) ∧
      (∏ i, (z i : ℂ) = 1 → ∑ i, (θ i : ℂ) = 0) := by
    have e i : Complex.exp (-I * (-Complex.arg (z i) : ℝ)) = z i := by
      simpa [mul_comm, Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (z i)
    by_cases hz : ∏ i, (z i : ℂ) = 1
    swap
    · exact ⟨_, e, fun h => (hz h).elim⟩
    rcases n with _ | n
    · exact ⟨_, e, fun _ => by simp⟩
    rw [← Finset.prod_congr rfl fun i _ => e i, ← Complex.exp_sum, ← Finset.mul_sum] at hz
    refine ⟨fun i => -Complex.arg (z i) - if i = 0 then ∑ j, -Complex.arg (z j) else 0, fun i => ?_,
      fun _ => by norm_cast; simp⟩
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, e]
    split_ifs
    · rw [Complex.ofReal_sum, hz, div_one]
    · simp
  refine ⟨_, isHermitian_conj g θ, fun hd => by rw [trace_conj, h₂ (det_conj' g _ ▸ h ▸ hd)], ?_⟩
  rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul, exp_conj_diagonal, h]
  simp [← h₁]

open scoped Matrix.Norms.L2Operator in
private theorem isPreconnected_of_exp {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    (h : ∀ U ∈ G, ∃ X ∈ lieAlgebraOf G, exp X = U) :
    IsPreconnected (G : Set (Matrix (Fin n) (Fin n) ℂ)) :=
  isPreconnected_of_forall 1 fun U hU => by
    obtain ⟨X, hX, rfl⟩ := h U hU
    exact ⟨range fun t : ℝ => exp (t • X), range_subset_iff.2 hX, ⟨0, by simp⟩, ⟨1, by simp⟩,
      isPreconnected_range (continuous_iff_continuousAt.2 fun t =>
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) X t).continuousAt)⟩

theorem isPreconnected_unitaryGroup :
    IsPreconnected (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) :=
  isPreconnected_of_exp fun _ hU => (exists_exp_eq hU).elim fun K h =>
    ⟨_, mem_lieAlgebraOf_unitaryGroup.2 ⟨K, h.1, rfl⟩, h.2.2⟩

theorem isPreconnected_specialUnitaryGroup :
    IsPreconnected (specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) :=
  isPreconnected_of_exp fun _ hU => (exists_exp_eq (mem_specialUnitaryGroup_iff.1 hU).1).elim
    fun K h => ⟨_, mem_lieAlgebraOf_specialUnitaryGroup.2
      ⟨K, h.1, h.2.1 (mem_specialUnitaryGroup_iff.1 hU).2, rfl⟩, h.2.2⟩

end Science.QuantumControl
