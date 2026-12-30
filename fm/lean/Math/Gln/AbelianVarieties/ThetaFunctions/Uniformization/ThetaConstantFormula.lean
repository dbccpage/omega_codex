import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.Defs
import Gln.AbelianVarieties.ThetaFunctions.Computability.Primes
import Gln.AbelianVarieties.ThetaFunctions.Exponential.EtaleChart
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.ThetaConstant

open Module Matrix AnalyticThetaSeries.K ThetaAlgebraization
open Five
open scoped InnerProductSpace
noncomputable section
namespace ThetaUniformization

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : Fld} [NumberField M] {e : Qb →+* ℂ} {ε : ℚ → Qb}

theorem null_eq {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (b : ThetaIndex (Fin g) 8) (h : Ω.IsSymm) :
    FalAlone.null Ω b = ex ((pq b).1 ⬝ᵥ (pq b).2 : ℚ) * ThetaSeriesValue Ω (re (pq b)) := by
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun i => (b.1 i : ℂ) / 8 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin g → ℂ, y = fun i => (b.2 i : ℂ) / 8 := ⟨_, rfl⟩
  have a₁ : cx (re (pq b)).1 = x := funext fun i => by simp [hx, cx, re, pq]
  have a₂ : cx (re (pq b)).2 = y := funext fun i => by simp [hy, cx, re, pq]
  have a₃ : (((pq b).1 ⬝ᵥ (pq b).2 : ℚ) : ℂ) = x ⬝ᵥ y := by simp [hx, hy, pq, dotProduct]
  rw [ThetaSeriesValue, AnalyticThetaSeries.K.theta, per, a₁, a₂, a₃, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  obtain ⟨z, hz⟩ : ∃ z : Fin g → ℂ, z = fun i => (l i : ℂ) := ⟨_, rfl⟩
  have c₁ : (fun i => l i + (b.1 i : ℂ) / 8) = z + x := by rw [hx, hz]; rfl
  have c₂ : (fun i => (b.2 i : ℂ) / 4) = 2 • y := funext fun i => by
    simp only [hy, Pi.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  have c₃ : x ⬝ᵥ Ω *ᵥ z = z ⬝ᵥ Ω *ᵥ x := by rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  rw [c₁, c₂, ← hz, ex, ex, ex, ← Complex.exp_add, ← Complex.exp_add]
  simp only [two_smul, mulVec_add, dotProduct_add, add_dotProduct, c₃]
  congr 1
  ring

end ThetaUniformization

end
