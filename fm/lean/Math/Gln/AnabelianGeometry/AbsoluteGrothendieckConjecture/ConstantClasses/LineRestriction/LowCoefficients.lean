import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LineRestriction.CycleValueAtOrigin

namespace AbsoluteGrothendieck.ConstantClassPlane.Line
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Matrix
noncomputable section

section Co
variable {K : Type} [NontriviallyNormedField K] [CharZero K] {R : ℕ}

theorem planeCoeff_finset_sum {ι : Type} (s : Finset ι) (f : ι → IteratedPowerSeries K) (i j : ℕ) :
    co (∑ a ∈ s, f a) i j = ∑ a ∈ s, co (f a) i j := by simp [co]

theorem planeCoeff_add₂ (f g : IteratedPowerSeries K) (i j : ℕ) : co (f + g) i j = co f i j + co g i j := by simp [co]

theorem coeff_mul_one_zero (f g : IteratedPowerSeries K) : co (f * g) 1 0 = co f 0 0 * co g 1 0 + co f 1 0 * co g 0 0 := by
  rw [co_mul, Finset.Nat.sum_antidiagonal_succ]; simp

theorem coeff_mul_zero_one (f g : IteratedPowerSeries K) : co (f * g) 0 1 = co f 0 0 * co g 0 1 + co f 0 1 * co g 0 0 := by
  rw [co_mul]; simp [Finset.Nat.sum_antidiagonal_succ]

theorem coeff_mul_zero_zero (f g : IteratedPowerSeries K) : co (f * g) 0 0 = co f 0 0 * co g 0 0 := by simp only [coeff_zero_zero_eq_valueAtOrigin, map_mul]

theorem eigensection_first_order_coeff {T : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)} {x : K} {w : Fin R → IteratedPowerSeries K} (hw : IsThetaEigenvector T x w) (i : Fin R) :
    ∑ j, co (T i j) 0 0 * co (w j) 0 0 = co (w i) 0 0 ∧
    ∑ j, (co (T i j) 0 0 * co (w j) 1 0 + co (T i j) 1 0 * co (w j) 0 0) = x * co (w i) 0 0 ∧
    ∑ j, (co (T i j) 0 0 * co (w j) 0 1 + co (T i j) 0 1 * co (w j) 0 0) = co (w i) 0 1 := by
  have h : PlaneEulerOperator (w i) + ∑ j, T i j * w j = (1 + kC x * PowerSeries.X) * w i := hw i
  have a0 : co (1 + kC x * PowerSeries.X : IteratedPowerSeries K) 0 0 = 1 := by simp [co]
  have a1 : co (1 + kC x * PowerSeries.X : IteratedPowerSeries K) 1 0 = x := by
    simp [co, kC, PowerSeries.coeff_one, PowerSeries.coeff_succ_mul_X]
  have a2 : co (1 + kC x * PowerSeries.X : IteratedPowerSeries K) 0 1 = 0 := by simp [co, PowerSeries.coeff_one]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := congrArg (co · 0 0) h
    simp only [planeCoeff_add₂ (PlaneEulerOperator _), planeCoeff_planeEulerOperator, planeCoeff_finset_sum, coeff_mul_zero_zero, a0] at h1
    simpa using h1
  · have h1 := congrArg (co · 1 0) h
    simp only [planeCoeff_add₂ (PlaneEulerOperator _), planeCoeff_planeEulerOperator, planeCoeff_finset_sum, coeff_mul_one_zero, a0, a1, Nat.cast_one, one_mul] at h1
    exact add_left_cancel h1
  · have h1 := congrArg (co · 0 1) h
    simp only [planeCoeff_add₂ (PlaneEulerOperator _), planeCoeff_planeEulerOperator, planeCoeff_finset_sum, coeff_mul_zero_one, a0, a2] at h1
    simpa using h1
end Co

variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem exists_cycle_origin_eq_sum_components (D : PlaneClassData p h R) : ∃ CY : ℝ, 0 ≤ CY ∧ ∀ (n : ℕ) (Ξ : Finset (Fin h → ℤ_[p])), D.IsLevelTransversal n Ξ →
    ∃ W : Fin R → Fin R → (Fin h → ℤ_[p]) → D.K, (∀ r r' ξ, ‖W r r' ξ‖ * D.r n ≤ CY) ∧
      ∀ (w : Fin R → IteratedPowerSeries D.K) (f : Fin R → (Fin h → ℤ_[p]) → IteratedPowerSeries D.K), (∀ r, D.IsLevelDecomposition₂ n D.F (w r) Ξ (f r)) →
        IsThetaEigenvector D.T D.x w → D.d w = 0 → ∀ r, co (w r) 0 0 = ∑ r', ∑ ξ ∈ Ξ, W r r' ξ * co (f r' ξ) 0 0 := by
  classical
  obtain ⟨c, hc, hβ⟩ := D.β_low
  obtain ⟨L, -, hL⟩ := D.lft
  obtain ⟨M, hM⟩ := (Set.finite_range (fun x : Fin R × Fin h => ‖L x.1 x.2‖)).bddAbove
  have hM' : ∀ i k, ‖L i k‖ ≤ |M| := fun i k => (hM ⟨(i, k), rfl⟩).trans (le_abs_self M)
  have hom : 0 ≤ expConvergenceRadius p := Real.rpow_nonneg (Nat.cast_nonneg p) _
  refine ⟨|M| * (expConvergenceRadius p / c), by positivity, fun n Ξ hΞ => ?_⟩
  choose π hπ using fun a => (hΞ.2 a).exists
  let ψ : Fin h → (Fin h → ℤ_[p]) →+ D.K := fun i =>
    ((D.io.comp (GaussFieldAbelConverse.zc p)).toAddMonoidHom).comp (Pi.evalAddMonoidHom (fun _ : Fin h => ℤ_[p]) i)
  have hψ : ∀ i a, ψ i a = D.io (GaussFieldAbelConverse.zc p (a i)) := fun i a => rfl
  have hr := D.r_pos n
  refine ⟨fun r r' ξ => ∑ i, L r i * ψ i (ξ + D.δ r' - π (ξ + D.δ r')), fun r r' ξ => ?_, fun w f hf hw hd r => ?_⟩
  · rw [← le_div_iff₀ hr]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    rw [norm_mul, mul_div_assoc]
    refine mul_le_mul (hM' r i) ?_ (norm_nonneg _) (abs_nonneg M)
    rw [hψ, D.norm_embedding_padicInt, le_div_iff₀ hr, le_div_iff₀ hc]
    have h1 : D.r n * ‖D.β (ξ + D.δ r' - π (ξ + D.δ r'))‖ < expConvergenceRadius p := (hπ _).2
    have h2 := hβ (ξ + D.δ r' - π (ξ + D.δ r'))
    have h3 := norm_le_pi_norm (ξ + D.δ r' - π (ξ + D.δ r')) i
    have h4 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h3 hc.le).trans h2) hr.le
    nlinarith
  · let Y : Fin R → D.K := fun j => co (w j) 0 0
    have hY : D.T.map (fun f => co f 0 0) *ᵥ Y = Y := funext fun i => (eigensection_first_order_coeff hw i).1
    have h1 := congrArg (· *ᵥ Y) hL
    simp only [← Matrix.mulVec_mulVec, hY] at h1
    have h2 : co (w r) 0 0 = ∑ i, L r i * ∑ r', D.io (GaussFieldAbelConverse.zc p (D.δ r' i)) * co (w r') 0 0 := (congrFun h1 r).symm
    have h3 : ∀ i, ∑ r', D.io (GaussFieldAbelConverse.zc p (D.δ r' i)) * co (w r') 0 0 =
        ∑ r', ∑ ξ ∈ Ξ, co (f r' ξ) 0 0 * ψ i (ξ + D.δ r' - π (ξ + D.δ r')) := fun i => by
      have h4 := sum_valueAtOrigin_mul_eq_sum_components D.toPB hΞ D.δ hf hd hπ (ψ i)
      simp only [← coeff_zero_zero_eq_valueAtOrigin] at h4
      rw [← h4]
      exact Finset.sum_congr rfl fun r' _ => mul_comm _ _
    rw [h2]
    simp only [h3, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun i _ => by ring

end
end AbsoluteGrothendieck.ConstantClassPlane.Line
