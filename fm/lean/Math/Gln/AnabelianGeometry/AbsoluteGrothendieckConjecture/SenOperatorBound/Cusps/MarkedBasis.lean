import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Cusps.CommutatorValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Cusps.FreeBasis
namespace AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCusps
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries
  AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem e1_b {F : Type} [Group F] [TopologicalSpace F] {R : ℕ} {b : Fin R → (⊤ : Subgroup F)}
    {μ : F → List (Fin R) → ℤ_[p]} (hμ : IsMagnusSeries₂ p b μ) (k : Fin R) (φ : Fin R → ℂ_[p]) :
    ev1 p (mu0 p μ 4 (b k : F)) φ = φ k := by
  simp only [ev1, mu0, hμ.2.2.2 k, wordSeriesOnePlusX]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem e1_comm {F : Type} [Group F] [TopologicalSpace F] {R : ℕ} {b : Fin R → (⊤ : Subgroup F)}
    {μ : F → List (Fin R) → ℤ_[p]} (hμ : IsMagnusSeries₂ p b μ) (a d : F) (φ : Fin R → ℂ_[p]) :
    ev1 p (mu0 p μ 4 (a * d * a⁻¹ * d⁻¹)) φ = 0 := (eval_magnus_commutator p hμ a d φ φ).1

theorem e2_comm {F : Type} [Group F] [TopologicalSpace F] {R : ℕ} {b : Fin R → (⊤ : Subgroup F)}
    {μ : F → List (Fin R) → ℤ_[p]} (hμ : IsMagnusSeries₂ p b μ) (a d : F) (φ ψ : Fin R → ℂ_[p]) :
    ev2 p (mu0 p μ 4 (a * d * a⁻¹ * d⁻¹)) φ ψ = ev1 p (mu0 p μ 4 a) φ * ev1 p (mu0 p μ 4 d) ψ -
      ev1 p (mu0 p μ 4 d) φ * ev1 p (mu0 p μ 4 a) ψ := (eval_magnus_commutator p hμ a d φ ψ).2

theorem handleGeneratorIndex_ne_of_ne {g m : ℕ} (q q' : Fin g × Fin 2) (h : q ≠ q') :
    ab m (finProdFinEquiv q) ≠ ab m (finProdFinEquiv q') := fun e =>
  h (finProdFinEquiv.injective (Fin.castAdd_injective _ _ e))

theorem cu_ne_ab {g m : ℕ} (c : Fin m) (j : Fin (g * 2)) : cu g c ≠ ab m j := by
  intro h
  have := congrArg Fin.val h
  have := j.isLt
  simp at *
  omega

theorem bs_ab_zero_eq_alpha {F : Type} [Group F] {g m : ℕ} (α β : Fin g → F) (x : Fin (m + 1) → F) (i : Fin g) :
    (bs α β x (ab m (finProdFinEquiv (i, 0))) : F) = α i := by simp [bs, surfaceBasisTop, gn]
theorem bs_ab_one_eq_beta {F : Type} [Group F] {g m : ℕ} (α β : Fin g → F) (x : Fin (m + 1) → F) (i : Fin g) :
    (bs α β x (ab m (finProdFinEquiv (i, 1))) : F) = β i := by simp [bs, surfaceBasisTop, gn]
theorem bs_cu_eq_castSucc₂ {F : Type} [Group F] {g m : ℕ} (α β : Fin g → F) (x : Fin (m + 1) → F) (c : Fin m) :
    (bs α β x (cu g c) : F) = x c.castSucc := by simp [bs]

end
end AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCusps
