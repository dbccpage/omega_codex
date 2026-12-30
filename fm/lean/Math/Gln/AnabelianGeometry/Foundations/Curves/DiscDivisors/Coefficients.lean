import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q.DeL
open PadicSections.G.LocalCurveModels
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)

theorem eq_of_laurent_coeff_eq {x y : K} (h : L.co x = L.co y) : x = y := by
  have h0 : ‖x - y‖ ≤ 0 := by
    rw [L.nr (x - y) 0 le_rfl]
    intro j i
    rw [map_sub, h, sub_self]
    simp
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

theorem laurent_coeff_mul_congr {x x' y y' : K} (j : Fin (r + 1)) (hx : L.co x j = L.co x' j) (hy : L.co y j = L.co y' j) :
    L.co (x * y) j = L.co (x' * y') j := by
  funext n
  have h1 := L.mu x y j n
  have h2 := L.mu x' y' j n
  rw [hx, hy] at h1
  exact h1.unique h2

theorem laurent_coeff_one₂ (j : Fin (r + 1)) (i : ℤ) : L.co 1 j i = if i = 0 then 1 else 0 := by
  have := L.cs 1 j i
  rwa [map_one] at this

theorem laurent_coeff_parameter_mul {e : K} (j : Fin (r + 1)) (he : L.co e j = fun i => if i = 1 then 1 else 0) (x : K) (n : ℤ) :
    L.co (e * x) j n = L.co x j (n - 1) := by
  have h1 := L.mu e x j n
  rw [he] at h1
  have h2 : HasSum (fun i : ℤ => (if i = 1 then (1 : S) else 0) * L.co x j (n - i)) (L.co x j (n - 1)) := by
    have : (fun i : ℤ => (if i = 1 then (1 : S) else 0) * L.co x j (n - i)) = fun i => if i = 1 then L.co x j (n - 1) else 0 := by
      funext i; split_ifs with hi <;> simp [hi]
    rw [this]; exact hasSum_ite_eq 1 _
  exact h1.unique h2

theorem laurent_coeff_parameter_inv {e e' : K} (j : Fin (r + 1)) (he : L.co e j = fun i => if i = 1 then 1 else 0) (h : e * e' = 1) (n : ℤ) :
    L.co e' j n = if n = -1 then 1 else 0 := by
  have := laurent_coeff_parameter_mul L j he e' (n + 1)
  rw [h, laurent_coeff_one₂] at this
  simp only [add_sub_cancel_right] at this
  rw [← this]
  congr 1
  exact propext ⟨fun h => by omega, fun h => by omega⟩

theorem laurent_coeff_parameter_inv_mul {e' : K} (j : Fin (r + 1)) (he : L.co e' j = fun i => if i = -1 then 1 else 0) (x : K) (n : ℤ) :
    L.co (e' * x) j n = L.co x j (n + 1) := by
  have h1 := L.mu e' x j n
  rw [he] at h1
  have h2 : HasSum (fun i : ℤ => (if i = -1 then (1 : S) else 0) * L.co x j (n - i)) (L.co x j (n + 1)) := by
    have : (fun i : ℤ => (if i = -1 then (1 : S) else 0) * L.co x j (n - i)) = fun i => if i = -1 then L.co x j (n + 1) else 0 := by
      funext i; split_ifs with hi <;> simp [hi]
    rw [this]; exact hasSum_ite_eq (-1) _
  exact h1.unique h2

theorem laurent_coeff_of_tendsto (f : LaurentCoefficientFamily r S) (hb : ∃ M : ℝ, ∀ j i, ‖f j i‖ ≤ M) (ht : ∀ j, Tendsto (f j) atBot (nhds 0)) :
    L.co (L.of f) = f := by
  have : ∃ x, L.co x = f := (L.rg f).2 ⟨hb, ht⟩
  exact Classical.epsilon_spec this

end PadicSections.G.LocalCurveModels.Q.DeL
