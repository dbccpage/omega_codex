import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaSeries
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open Matrix MeasureTheory ArtinSoluble.Z.K ArtinGalois.Z
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GaussianCocycleRelation
variable {J : Type} [Fintype J] [DecidableEq J]

def qf (H : J → J → ℂ) (x : J → ℂ) : ℝ := (∑ i, ∑ j, star (x i) * H i j * x j).re

theorem star_dotProduct_mulVec_eq_sum (H : J → J → ℂ) (x : J → ℂ) : star x ⬝ᵥ (Matrix.of H *ᵥ x) = ∑ i, ∑ j, star (x i) * H i j * x j := by
  simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

theorem dom_iff (H : J → J → ℂ) : H ∈ Dom J ↔ ∀ x : J → ℂ, x ≠ 0 → 0 < qf H x := by
  have e : ∀ x : J → ℂ, star x ⬝ᵥ ((Matrix.of H + (Matrix.of H)ᴴ) *ᵥ x) = ((2 * qf H x : ℝ) : ℂ) := by
    intro x
    have h2 : star x ⬝ᵥ ((Matrix.of H)ᴴ *ᵥ x) = star (star x ⬝ᵥ (Matrix.of H *ᵥ x)) := by
      simp only [dotProduct, mulVec, conjTranspose_apply, of_apply, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [add_mulVec, dotProduct_add, h2, Complex.star_def, Complex.add_conj, star_dotProduct_mulVec_eq_sum, qf]
  simp only [Dom, Set.mem_setOf_eq, posDef_iff_dotProduct_mulVec, e, Complex.zero_lt_real]
  exact ⟨fun h x hx => by linarith [h.2 hx], fun h => ⟨isHermitian_add_transpose_self _, fun x hx => by linarith [h x hx]⟩⟩

theorem hermitianPartForm_add (H H' : J → J → ℂ) (x : J → ℂ) : qf (H + H') x = qf H x + qf H' x := by
  simp only [qf, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, Complex.add_re]

theorem hermitianPartForm_smul (c : ℝ) (H : J → J → ℂ) (x : J → ℂ) : qf ((c : ℂ) • H) x = c * qf H x := by
  simp only [qf, Pi.smul_apply, smul_eq_mul]
  rw [← Complex.re_ofReal_mul, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem hermitianPartForm_sum {ι : Type} (s : Finset ι) (F : ι → J → J → ℂ) (x : J → ℂ) : qf (∑ k ∈ s, F k) x = ∑ k ∈ s, qf (F k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qf]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hermitianPartForm_add, ih]

theorem qf_smul_vector (c : ℝ) (H : J → J → ℂ) (x : J → ℂ) : qf H ((c : ℂ) • x) = c ^ 2 * qf H x := by
  have e : ∀ i j, star (((c : ℂ) • x) i) * H i j * ((c : ℂ) • x) j = ((c ^ 2 : ℝ) : ℂ) * (star (x i) * H i j * x j) :=
    fun i j => by simp [Complex.conj_ofReal]; ring
  simp only [qf, e, ← Finset.mul_sum, Complex.re_ofReal_mul]

theorem abs_hermitianPartForm_le (B : J → J → ℂ) (x : J → ℂ) : |qf B x| ≤ (Fintype.card J : ℝ) ^ 2 * ‖B‖ * ‖x‖ ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc ∑ i, ‖∑ j, star (x i) * B i j * x j‖ ≤ ∑ i : J, ∑ j : J, ‖x‖ * ‖B‖ * ‖x‖ := by
        refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_mul, norm_star]
        gcongr
        · exact norm_le_pi_norm x i
        · exact (norm_le_pi_norm (B i) j).trans (norm_le_pi_norm B i)
        · exact norm_le_pi_norm x j
    _ = _ := by simp [Finset.sum_const]; ring

theorem continuous_hermitianPartForm (H : J → J → ℂ) : Continuous (qf H) := by
  unfold qf; fun_prop

variable [Nonempty J]

theorem margin {H : J → J → ℂ} (hH : H ∈ Dom J) : ∃ m > 0, ∀ x, m * ‖x‖ ^ 2 ≤ qf H x := by
  have hne : (Metric.sphere (0 : J → ℂ) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨x0, hx0, hmin⟩ := (isCompact_sphere (0 : J → ℂ) 1).exists_isMinOn hne (continuous_hermitianPartForm H).continuousOn
  have hxZeroNe : x0 ≠ 0 := fun h => by simp [h] at hx0
  refine ⟨qf H x0, (dom_iff H).1 hH x0 hxZeroNe, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp [qf]
  have nx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hs : ((‖x‖⁻¹ : ℝ) : ℂ) • x ∈ Metric.sphere (0 : J → ℂ) 1 := by
    simp [norm_smul, nx.ne']
  have := hmin hs
  simp only [Set.mem_setOf_eq, qf_smul_vector] at this
  calc qf H x0 * ‖x‖ ^ 2 ≤ (‖x‖⁻¹ ^ 2 * qf H x) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
    _ = qf H x := by field_simp

theorem dom_open : IsOpen (Dom J) := by
  rw [Metric.isOpen_iff]
  intro H hH
  obtain ⟨m, m0, hm⟩ := margin hH
  refine ⟨m / ((Fintype.card J : ℝ) ^ 2 + 1), by positivity, fun H' h' => (dom_iff H').2 fun x hx => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at h'
  have e : H' = H + (H' - H) := by abel
  have nx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have a := abs_hermitianPartForm_le (H' - H) x
  have b := hm x
  have c : (Fintype.card J : ℝ) ^ 2 * ‖H' - H‖ < m := by
    rw [lt_div_iff₀ (by positivity)] at h'; nlinarith [norm_nonneg (H' - H), sq_nonneg (Fintype.card J : ℝ)]
  rw [e, hermitianPartForm_add]
  have := abs_le.1 a
  nlinarith [mul_lt_mul_of_pos_right c (pow_pos nx 2)]

theorem dom_sum {ι : Type} [Fintype ι] (H : ι → J → J → ℂ) (hH : ∀ k, H k ∈ Dom J) (t : ι → ℝ) (ht : ∀ k, 0 ≤ t k)
    (k0 : ι) (hk0 : 0 < t k0) : (∑ k, (t k : ℂ) • H k) ∈ Dom J := by
  refine (dom_iff _).2 fun x hx => ?_
  rw [hermitianPartForm_sum]; simp only [hermitianPartForm_smul]
  calc 0 < t k0 * qf (H k0) x := mul_pos hk0 ((dom_iff _).1 (hH k0) x hx)
    _ ≤ ∑ k, t k * qf (H k) x := Finset.single_le_sum (f := fun k => t k * qf (H k) x)
        (fun k _ => mul_nonneg (ht k) ((dom_iff _).1 (hH k) x hx).le) (Finset.mem_univ k0)

theorem dom_smul {H : J → J → ℂ} (hH : H ∈ Dom J) {r : ℝ} (hr : 0 < r) : (r : ℂ) • H ∈ Dom J :=
  (dom_iff _).2 fun x hx => by rw [hermitianPartForm_smul]; exact mul_pos hr ((dom_iff _).1 hH x hx)

end ArtinGaloisProofs.GaussianCocycleRelation
