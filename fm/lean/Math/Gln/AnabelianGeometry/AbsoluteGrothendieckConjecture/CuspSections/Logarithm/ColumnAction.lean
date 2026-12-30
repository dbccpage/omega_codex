import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.Main
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
  Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime] {R : ℕ}
variable {V : Type} [Group V] [TopologicalSpace V] {b : Fin R → (⊤ : Subgroup V)}
  {μ : V → List (Fin R) → ℤ_[p]}

theorem log_l3_zero (x : W0 R 2 → ℂ_[p]) (hx : x emptyWord = 0) : log_l3 p x = 0 := by
  have h : truncMul x (truncMul x x) = 0 := by
    funext w
    have h := iterate_truncMul_apply_eq_zero_of_length_lt x hx 3 w (by have := w.2; omega)
    simpa [Function.iterate_succ_apply', truncMul_truncOne] using h
  rw [log_l3, h, smul_zero]

def log_L (μ : V → List (Fin R) → ℤ_[p]) (z : V) : W0 R 2 → Fin 3 → ℤ_[p] := fun w =>
  ![2 * μ (z ^ 0) w.1, -μ (z ^ 2) w.1 + 4 * μ (z ^ 1) w.1 - 3 * μ (z ^ 0) w.1,
    μ (z ^ 2) w.1 - 2 * μ (z ^ 1) w.1 + μ (z ^ 0) w.1]

def log_c (μ : V → List (Fin R) → ℤ_[p]) (z : V) (i : Fin 3) : W0 R 2 → ℂ_[p] :=
  fun w => padicIntToComplexPadic p (log_L p μ z w i)

theorem log_c0 (z : V) : log_c p μ z 0 = (2 : ℂ_[p]) • mu0 p μ 2 (z ^ 0) := by
  funext w
  simp [log_c, log_L, mu0, map_ofNat]
theorem log_c1 (z : V) : log_c p μ z 1 = -mu0 p μ 2 (z ^ 2) + (4 : ℂ_[p]) • mu0 p μ 2 (z ^ 1)
    - (3 : ℂ_[p]) • mu0 p μ 2 (z ^ 0) := by
  funext w
  simp [log_c, log_L, mu0, map_ofNat]
theorem log_c2 (z : V) : log_c p μ z 2 = mu0 p μ 2 (z ^ 2) - (2 : ℂ_[p]) • mu0 p μ 2 (z ^ 1)
    + mu0 p μ 2 (z ^ 0) := by
  funext w
  simp [log_c, log_L, mu0, map_ofNat]

theorem log_c_nil (hμ : IsMagnusSeries₂ p b μ) (z : V) :
    log_c p μ z 0 emptyWord = 2 ∧ log_c p μ z 1 emptyWord = 0 ∧ log_c p μ z 2 emptyWord = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [log_c0, magnusTruncation_emptyWord p hμ]
  · simp [log_c1, magnusTruncation_emptyWord p hμ]; norm_num
  · simp [log_c2, magnusTruncation_emptyWord p hμ]; norm_num

theorem log_c_act (hμ : IsMagnusSeries₂ p b μ) (z : V) (A : W0 R 2 → W0 R 2 → ℂ_[p]) (c d : ℂ_[p])
    (hA : ∀ n : ℕ, infiniteMatrixMulVec p A (mu0 p μ 2 (z ^ n)) =
      log_P p (mu0 p μ 2 z - truncOne) (c + d * (n : ℂ_[p]))) :
    infiniteMatrixMulVec p A (log_c p μ z 0) = log_c p μ z 0 + c • log_c p μ z 1 + c ^ 2 • log_c p μ z 2 ∧
    infiniteMatrixMulVec p A (log_c p μ z 1) = d • log_c p μ z 1 + (2 * c * d) • log_c p μ z 2 ∧
    infiniteMatrixMulVec p A (log_c p μ z 2) = d ^ 2 • log_c p μ z 2 := by
  have hx0 : (mu0 p μ 2 z - truncOne : W0 R 2 → ℂ_[p]) emptyWord = 0 := by simp [magnusTruncation_emptyWord p hμ, truncOne]
  have h3 := log_l3_zero p _ hx0
  simp only [log_c0, log_c1, log_c2, app_smul, app_add, app_sub, app_neg, hA]
  simp only [log_pow p hμ (by norm_num : 2 ≤ 3), log_P, h3, smul_zero, add_zero]
  push_cast
  refine ⟨?_, ?_, ?_⟩ <;> module

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂
