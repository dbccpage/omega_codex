import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Lemmas

open Filter Matrix ComplexConjugate MeasureTheory Topology
open ModelCorollaries.Statement (HasMean)
open SteinbergRankThree.Full.Input (Mean)

noncomputable section
namespace GeneralLinearForms.Link.ST

namespace Der

theorem exists_deriv {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {γ : ℝ → A} (c : Continuous γ)
    (m : ∀ s t, γ (s + t) = γ s * γ t) (o : γ 0 = 1) : ∃ X, ∀ t, HasDerivAt γ (γ t * X) t := by
  set F : ℝ → A := fun t => ∫ s in (0 : ℝ)..t, γ s with hF
  have d t : HasDerivAt F (γ t) t := (c.integral_hasStrictDerivAt 0 t).hasDerivAt
  have l := hasDerivAt_iff_tendsto_slope_zero.1 (d 0)
  rw [o] at l
  obtain ⟨ε, u, hu⟩ := (l.eventually (Units.isOpen.mem_nhds isUnit_one)).exists
  have F0 : F 0 = 0 := by simp [hF]
  simp only [zero_add, F0, sub_zero] at hu
  have e t : γ t * F ε = F (t + ε) - F t := by
    have := (ContinuousLinearMap.mul ℝ A (γ t)).intervalIntegral_comp_comm (μ := volume) (c.intervalIntegrable 0 ε)
    simp only [ContinuousLinearMap.mul_apply', ← m, intervalIntegral.integral_comp_add_left, add_zero] at this
    simp only [hF]
    rw [← this, intervalIntegral.integral_interval_sub_left (c.intervalIntegrable ..) (c.intervalIntegrable ..)]
  have g : γ = fun t => (ε⁻¹ • (F (t + ε) - F t)) * (u⁻¹ : Aˣ) := by
    funext t
    rw [← e, ← mul_smul_comm, ← hu, Units.mul_inv_cancel_right]
  obtain ⟨X, hX⟩ : ∃ X, HasDerivAt γ X 0 :=
    ⟨_, by rw [g]; exact ((((d (0 + ε)).comp_add_const 0 ε).sub (d 0)).const_smul ε⁻¹).mul_const _⟩
  refine ⟨X, fun t => ?_⟩
  have : HasDerivAt (fun s => γ t * γ (s - t)) (γ t * X) t := (HasDerivAt.comp_sub_const t t (by simpa using hX)).const_mul _
  simpa [← m] using this

theorem hasDerivAt_matrix {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ} {X : Matrix (Fin d) (Fin d) ℂ} {t : ℝ} :
    HasDerivAt f X t ↔ ∀ a b, HasDerivAt (fun s => f s a b) (X a b) t :=
  (hasDerivAt_pi (φ := f) (φ' := X)).trans (forall_congr' fun _ => hasDerivAt_pi)

variable {J : Type} [Fintype J] {n : J → ℕ}

theorem tan_iff {c : ℝ → UnitaryGroupProduct₂ n} {X : MM n} : Tan c X ↔ c 0 = 1 ∧ ∀ i, HasDerivAt (fun t => (c t i).1) (X i) 0 := by
  simp only [Tan, hasDerivAt_matrix]

theorem zero_eq {γ : ℝ → UnitaryGroupProduct₂ n} (h : OnePar γ) : γ 0 = 1 := by
  have := h.2 0 0
  rw [add_zero] at this
  exact left_eq_mul.1 this

end Der

open scoped Matrix.Norms.L2Operator in
theorem st_der {J : Type} [Fintype J] (n : J → ℕ) : St_der n := by
  intro γ h
  have o := Der.zero_eq h
  have c := h.1
  have k i : ∃ X, ∀ t, HasDerivAt (fun t => (γ t i).1) ((γ t i).1 * X) t :=
    Der.exists_deriv (by fun_prop) (fun s t => by rw [h.2]; rfl) (by rw [o]; rfl)
  choose X hX using k
  refine ⟨X, Der.tan_iff.2 ⟨o, fun i => by simpa [o] using hX i 0⟩, ?_⟩
  rintro i ⟨x, e⟩
  refine ⟨Complex.exp x, ?_⟩
  ext a b
  have d (t : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (-x * t) * (γ t i).1 a b) 0 t := by
    have p := Der.hasDerivAt_matrix.1 (hX i t) a b
    have q : HasDerivAt (fun t : ℝ => Complex.exp (-x * t)) (Complex.exp (-x * t) * (-x * 1)) t :=
      ((hasDerivAt_id (t : ℂ)).const_mul (-x)).cexp.comp_ofReal
    convert q.mul p using 1
    simp [e]; ring
  have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
  simp only [o, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at this
  rw [Matrix.smul_apply, smul_eq_mul]
  change _ = _ * ((1 : UnitaryGroupProduct₂ n) i).1 a b
  rw [← this, ← mul_assoc, ← Complex.exp_add]; simp

end GeneralLinearForms.Link.ST
