import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.IntegerNormBound
noncomputable section
open Filter Topology Classical PadicSections.G.LtL_L1_A
namespace PadicSections.G.LtL_L1_B
open PadicSections.G.LocalCurveModels

variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)

theorem laurentCoeff_derivative (x : K) : L.co (L.de x) = fun j n => (n + 1 : ℤ) * L.co x j (n + 1) := by
  have := L.ul.1
  refine laurentCoeff_of L ⟨‖x‖, fun j n => ?_⟩ fun j => ?_
  · refine (norm_mul_le _ _).trans ?_
    calc ‖((n + 1 : ℤ) : S)‖ * ‖L.co x j (n + 1)‖ ≤ 1 * ‖x‖ :=
          mul_le_mul (norm_intCast_le_one_of_norm_one_le L.ul.2.2 _) (norm_laurentCoeff_le L x j _) (norm_nonneg _) zero_le_one
      _ = ‖x‖ := one_mul _
  · exact isBoundedUnder_le_mul_tendsto_zero
      (isBoundedUnder_of ⟨1, fun n => norm_intCast_le_one_of_norm_one_le L.ul.2.2 (n + 1)⟩)
      ((tendsto_laurentCoeff_atBot L x j).comp (tendsto_atBot_add_const_right _ 1 tendsto_id))

theorem laurentCoeff_derivative_apply (x : K) (j : Fin (r + 1)) (n : ℤ) :
    L.co (L.de x) j n = ((n + 1 : ℤ) : S) * L.co x j (n + 1) := by
  rw [laurentCoeff_derivative]

theorem laurentDerivative_add (x y : K) : L.de (x + y) = L.de x + L.de y :=
  laurentCoeff_injective L (funext fun j => funext fun n => by
    rw [laurentCoeff_add₃, laurentCoeff_derivative_apply, laurentCoeff_derivative_apply, laurentCoeff_derivative_apply, laurentCoeff_add₃, mul_add])

theorem norm_laurentDerivative_le (x : K) : ‖L.de x‖ ≤ ‖x‖ := by
  have := L.ul.1
  refine (L.nr _ _ (norm_nonneg x)).2 fun j n => ?_
  rw [laurentCoeff_derivative_apply]
  calc ‖((n + 1 : ℤ) : S) * L.co x j (n + 1)‖ ≤ ‖((n + 1 : ℤ) : S)‖ * ‖L.co x j (n + 1)‖ :=
        norm_mul_le _ _
    _ ≤ 1 * ‖x‖ := mul_le_mul (norm_intCast_le_one_of_norm_one_le L.ul.2.2 _) (norm_laurentCoeff_le L x j _) (norm_nonneg _) zero_le_one
    _ = ‖x‖ := one_mul _

theorem residue_laurentDerivative (x : K) : L.re (L.de x) = 0 := by
  unfold Lr.re
  simp [laurentCoeff_derivative_apply]

theorem laurentDerivative_mul (x y : K) : L.de (x * y) = x * L.de y + y * L.de x := by
  refine laurentCoeff_injective L (funext fun j => funext fun n => ?_)
  rw [laurentCoeff_add₃, laurentCoeff_derivative_apply]
  have h1 := L.mu x (L.de y) j n
  have h2 := ((Equiv.subLeft (n + 1)).hasSum_iff).2 (L.mu y (L.de x) j n)
  have h3 := (L.mu x y j (n + 1)).mul_left ((n + 1 : ℤ) : S)
  have hfun : (fun i => L.co x j i * L.co (L.de y) j (n - i) +
      ((fun i => L.co y j i * L.co (L.de x) j (n - i)) ∘ (Equiv.subLeft (n + 1))) i) =
      fun i => ((n + 1 : ℤ) : S) * (L.co x j i * L.co y j (n + 1 - i)) := by
    funext i
    simp only [Function.comp_apply, Equiv.subLeft_apply, laurentCoeff_derivative_apply]
    rw [show n - i + 1 = n + 1 - i by ring, show n - (n + 1 - i) + 1 = i by ring]
    push_cast
    ring
  have h4 := h1.add h2
  rw [hfun] at h4
  exact h3.unique h4

end PadicSections.G.LtL_L1_B
