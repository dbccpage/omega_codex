import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.GaussNormTrace

namespace AbsoluteGrothendieck.SenOperatorFreeProP.BB
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D MvPowerSeries

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem gauss_pow_entry {d e : ℕ} {r : ℝ} (hr : 0 < r)
    (T : Matrix (Fin e) (Fin e) (MvPowerSeries (Fin d) ℂ_[p])) {B : ℝ} (hB : 0 ≤ B)
    (hT : ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] d r ∧ polyradiusGaussNorm (fun _ => r) (T i j) ≤ B) :
    ∀ m : ℕ, ∀ i j, (T ^ (m + 1)) i j ∈ tateAlgebraEqualRadius ℂ_[p] d r ∧
      polyradiusGaussNorm (fun _ => r) ((T ^ (m + 1)) i j) ≤ B ^ (m + 1) := by
  intro m
  induction m with
  | zero => simpa using hT
  | succ m ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    refine sum_mem_and_polyradiusGaussNorm_sum_le p hr _ _ (pow_nonneg hB _) fun k _ => ⟨
      (tateAlgebraEqualRadius ℂ_[p] d r).mul_mem (ih i k).1 (hT k j).1, ?_⟩
    rw [gaussNorm_equalRadius_mul hr (ih i k).1 (hT k j).1, pow_succ]
    exact mul_le_mul (ih i k).2 (hT k j).2
      (MvPowerSeries.gaussNorm_nonneg _ _ _ fun _ => norm_nonneg _) (pow_nonneg hB _)

theorem gauss_tr_pow {d e : ℕ} {r : ℝ} (hr : 0 < r)
    (T : Matrix (Fin e) (Fin e) (MvPowerSeries (Fin d) ℂ_[p])) {B : ℝ} (hB : 0 ≤ B)
    (hT : ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] d r ∧ polyradiusGaussNorm (fun _ => r) (T i j) ≤ B)
    (j : ℕ) (hj : 1 ≤ j) :
    Matrix.trace (T ^ j) ∈ tateAlgebraEqualRadius ℂ_[p] d r ∧
      polyradiusGaussNorm (fun _ => r) (Matrix.trace (T ^ j)) ≤ B ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  unfold Matrix.trace
  exact sum_mem_and_polyradiusGaussNorm_sum_le p hr _ _ (pow_nonneg hB _) fun i _ =>
    gauss_pow_entry p hr T hB hT m i i

theorem gauss_tr_pow_rpow {d e : ℕ} {r : ℝ} (hr : 0 < r)
    (T : Matrix (Fin e) (Fin e) (MvPowerSeries (Fin d) ℂ_[p])) (n : ℕ) (C : ℝ)
    (hT : ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] d r ∧
      polyradiusGaussNorm (fun _ => r) (T i j) ≤ (p : ℝ) ^ ((n : ℝ) + C))
    (j : ℕ) (hj : 1 ≤ j) :
    Matrix.trace (T ^ j) ∈ tateAlgebraEqualRadius ℂ_[p] d r ∧
      polyradiusGaussNorm (fun _ => r) (Matrix.trace (T ^ j)) ≤ (p : ℝ) ^ ((j : ℝ) * n + j * C) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨h1, h2⟩ := gauss_tr_pow p hr T (Real.rpow_nonneg hp0.le _) hT j hj
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
  ring_nf

theorem ev_tr_pow {d e : ℕ} {r : ℝ} {z : Fin d → ℂ_[p]} (hz : ∀ k, ‖z k‖ ≤ r)
    (T : Matrix (Fin e) (Fin e) (MvPowerSeries (Fin d) ℂ_[p]))
    (hT : ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] d r) (j : ℕ) :
    evalCpPowerSeries p z (Matrix.trace (T ^ j)) =
      Matrix.trace (Matrix.of (fun a b => evalCpPowerSeries p z (T a b)) ^ j) := by
  set S := tateAlgebraEqualRadius ℂ_[p] d r
  let T' : Matrix (Fin e) (Fin e) S := fun a b => ⟨T a b, hT a b⟩
  let E := tateAlgebraEvalHom p hz
  have h1 : T = S.subtype.mapMatrix T' := by ext a b; rfl
  have h2 : Matrix.of (fun a b => evalCpPowerSeries p z (T a b)) = E.mapMatrix T' := by ext a b; rfl
  have h3 : ∀ {R : Type} [CommRing R] (φ : S →+* R) (A : Matrix (Fin e) (Fin e) S),
      (φ.mapMatrix A).trace = φ A.trace := fun φ A => by
    simp [Matrix.trace, map_sum]
  rw [h2, h1, ← map_pow, ← map_pow, h3, h3]
  rfl

end
end AbsoluteGrothendieck.SenOperatorFreeProP.BB
