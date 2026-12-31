import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.JacobiTrudi.DeterminantBound

open Finset Matrix
open scoped Classical Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacobiTrudiExpansion

variable {J : ℕ} {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def EndomorphismMatrixNorm (A : Module.End ℂ V) : ℝ := ‖LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V) A‖

theorem endNorm_zero : EndomorphismMatrixNorm (0 : Module.End ℂ V) = 0 := by simp [EndomorphismMatrixNorm]
theorem operatorNorm_nonneg (A : Module.End ℂ V) : 0 ≤ EndomorphismMatrixNorm A := norm_nonneg _
theorem endNorm_add_le (A B : Module.End ℂ V) : EndomorphismMatrixNorm (A + B) ≤ EndomorphismMatrixNorm A + EndomorphismMatrixNorm B := by
  unfold EndomorphismMatrixNorm; rw [map_add]; exact norm_add_le _ _
theorem endNorm_neg (A : Module.End ℂ V) : EndomorphismMatrixNorm (-A) = EndomorphismMatrixNorm A := by
  unfold EndomorphismMatrixNorm; rw [map_neg, norm_neg]
theorem endNorm_mul_le (A B : Module.End ℂ V) : EndomorphismMatrixNorm (A * B) ≤ EndomorphismMatrixNorm A * EndomorphismMatrixNorm B := by
  unfold EndomorphismMatrixNorm; rw [map_mul]; exact norm_mul_le _ _
theorem operatorNorm_smul (c : ℂ) (A : Module.End ℂ V) : EndomorphismMatrixNorm (c • A) = ‖c‖ * EndomorphismMatrixNorm A := by
  unfold EndomorphismMatrixNorm; rw [map_smul, norm_smul]
theorem operatorNorm_sum_le {ι : Type} (s : Finset ι) (f : ι → Module.End ℂ V) : EndomorphismMatrixNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, EndomorphismMatrixNorm (f i) := by
  unfold EndomorphismMatrixNorm; rw [map_sum]; exact norm_sum_le _ _

theorem coord_bd (φ : V) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Module.End ℂ V) r, ‖(Module.finBasis ℂ V).repr (A φ) r‖ ≤ C * EndomorphismMatrixNorm A := by
  let f : Fin (Module.finrank ℂ V) → (Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ →ₗ[ℂ] ℂ) := fun r =>
    ((Module.finBasis ℂ V).coord r) ∘ₗ (LinearMap.applyₗ φ) ∘ₗ (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V)).symm.toLinearMap
  have hb : ∀ r, ∃ C, 0 < C ∧ ∀ M, ‖f r M‖ ≤ C * ‖M‖ := fun r =>
    SemilinearMapClass.bound_of_continuous (f r) (LinearMap.continuous_of_finiteDimensional (f r))
  choose Cf hC0 hCf using hb
  refine ⟨∑ r, Cf r, Finset.sum_nonneg fun r _ => (hC0 r).le, fun A r => ?_⟩
  have h1 := hCf r (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V) A)
  have h2 : f r (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V) A) = (Module.finBasis ℂ V).repr (A φ) r := by
    simp [f]
  rw [h2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact Finset.single_le_sum (f := Cf) (fun r _ => (hC0 r).le) (Finset.mem_univ r)

theorem seq_bd (ρ : ℝ) (hρ : 0 < ρ) (x : ℕ → Module.End ℂ V)
    (h : ∀ l : Module.End ℂ V →ₗ[ℂ] ℂ, ∃ K : ℝ, ∀ n, ‖l (x n)‖ ≤ K * ρ ^ n) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n, EndomorphismMatrixNorm (x n) ≤ K * ρ ^ n := by
  let bE := Module.finBasis ℂ (Module.End ℂ V)
  choose Kf hKf using fun k => h (bE.coord k)
  refine ⟨∑ k, |Kf k| * EndomorphismMatrixNorm (bE k), Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (operatorNorm_nonneg _), fun n => ?_⟩
  conv_lhs => rw [← bE.sum_repr (x n)]
  refine (operatorNorm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [operatorNorm_smul]
  have h1 : ‖bE.repr (x n) k‖ ≤ |Kf k| * ρ ^ n :=
    (hKf k n).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  calc _ ≤ |Kf k| * ρ ^ n * EndomorphismMatrixNorm (bE k) := mul_le_mul_of_nonneg_right h1 (operatorNorm_nonneg _)
    _ = _ := by ring

theorem exists_operatorNorm_hz_le_mul_zpow (hG : EigenvectorFromZeros.RecurrentVectorSequenceGrowth) (T : ℕ → Module.End ℂ V) (ρ₀ ρ : ℝ) (h0 : 0 ≤ ρ₀) (hρ : ρ₀ < ρ) (hT0 : T 0 = 1)
    (hcom : ∀ i j, Commute (T i) (T j))
    (hroot : ∀ ψ ≠ 0, ∀ τ : ℕ → ℂ, (∀ i ≤ J, T i ψ = τ i • ψ) → ∀ b : ℂ, ∑ i ∈ Finset.range (J + 1), (-1) ^ i * τ i * b ^ (J - i) = 0 → ‖b‖ ≤ ρ₀)
    (ι : R →+* Module.End ℂ V) (t : ℕ → R) (ht : ∀ i, ι (t i) = T i) (ht0 : t 0 = 1) :
    ∃ K : ℝ, ∀ n : ℤ, EndomorphismMatrixNorm (ι (hz t J n)) ≤ K * ρ ^ n := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt h0 hρ
  let x : ℕ → Module.End ℂ V := fun n => ι (hz t J ((n : ℤ) - J + 1))
  have hx : ∀ n, ∑ i ∈ Finset.range (J + 1), ((-1 : ℂ) ^ i) • LinearMap.mulLeft ℂ (T i) (x (n + J - i)) = 0 := by
    intro n
    have := congrArg ι (alternating_sum_mul_hz_eq_zero (J := J) t ht0 ((n : ℤ) + 1) (by omega))
    simp only [map_sum, map_mul, map_pow, map_neg, map_one, ht, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ J := by have := Finset.mem_range.1 hi; omega
    have e : ((n + J - i : ℕ) : ℤ) - J + 1 = (n : ℤ) + 1 - i := by omega
    simp only [x, e, LinearMap.mulLeft_apply]
    rcases Nat.even_or_odd i with h | h <;> simp [h.neg_one_pow]
  obtain ⟨K, hK0, hK⟩ := seq_bd ρ hρ0 x (hG J (Module.End ℂ V) (fun i => LinearMap.mulLeft ℂ (T i)) ρ₀ ρ h0 hρ
    (by simp only [hT0]; exact LinearMap.mulLeft_one ..)
    (fun i j => LinearMap.ext fun A => by
      simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, ← mul_assoc, (hcom i j).eq])
    (fun A hA τ hτ b hb => by
      obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hA (LinearMap.ext hc)
      refine hroot (A v) hv τ (fun i hi => ?_) b hb
      have := congrArg (fun B : Module.End ℂ V => B v) (hτ i hi)
      simpa using this) x hx)
  refine ⟨K * ρ ^ ((J : ℤ) - 1) + EndomorphismMatrixNorm (1 : Module.End ℂ V), fun n => ?_⟩
  have p1 : 0 ≤ K * ρ ^ ((J : ℤ) - 1) := by positivity
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [hz_eq_zero_of_neg _ _ hn, map_zero, endNorm_zero]
    have := operatorNorm_nonneg (1 : Module.End ℂ V)
    positivity
  · rw [completeSymm_zero, map_one, zpow_zero, mul_one]; linarith
  · have e : ι (hz t J n) = x (n + J - 1).toNat := by
      simp only [x]; congr 2; omega
    rw [e]
    refine (hK _).trans ?_
    have e2 : ρ ^ (n + J - 1).toNat = ρ ^ ((J : ℤ) - 1) * ρ ^ n := by
      rw [← zpow_natCast, ← zpow_add₀ hρ0.ne']; congr 1; omega
    rw [e2]
    have := mul_nonneg (operatorNorm_nonneg (1 : Module.End ℂ V)) (zpow_nonneg hρ0.le n)
    nlinarith

end GeneralLinearForms.Proofs₂.JacobiTrudiExpansion
