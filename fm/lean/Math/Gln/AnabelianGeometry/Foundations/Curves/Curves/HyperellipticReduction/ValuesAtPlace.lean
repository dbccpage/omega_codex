import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace K
namespace PlaceFunctionValue

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

def Val (V : PadicSections.B.HPlace K F) (z : F) (α : K) : Prop := V.1.valuation (z - algebraMap K F α) < 1

theorem cval (V : PadicSections.B.HPlace K F) {c : K} (hc : c ≠ 0) : V.1.valuation (algebraMap K F c) = 1 := by
  have h1 : algebraMap K F c ∈ V.1 := V.2.1 c
  have h2 : (algebraMap K F c)⁻¹ ∈ V.1 := by rw [← map_inv₀]; exact V.2.1 _
  have hc' : algebraMap K F c ≠ 0 := by simpa using hc
  have e : V.1.valuation (algebraMap K F c) * V.1.valuation (algebraMap K F c)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc', map_one]
  refine le_antisymm ((V.1.valuation_le_one_iff _).2 h1) ?_
  calc (1 : _) = _ := e.symm
    _ ≤ V.1.valuation (algebraMap K F c) := mul_le_of_le_one_right' ((V.1.valuation_le_one_iff _).2 h2)

theorem cle (V : PadicSections.B.HPlace K F) (c : K) : V.1.valuation (algebraMap K F c) ≤ 1 :=
  (V.1.valuation_le_one_iff _).2 (V.2.1 c)

theorem const (V : PadicSections.B.HPlace K F) (c : K) : Val V (algebraMap K F c) c := by simp [Val]

theorem mem {V : PadicSections.B.HPlace K F} {z : F} {α : K} (h : Val V z α) : z ∈ V.1 := by
  have e : z = (z - algebraMap K F α) + algebraMap K F α := by ring
  rw [e]; exact V.1.add_mem _ _ ((V.1.valuation_le_one_iff _).1 h.le) (V.2.1 α)

theorem uniq {V : PadicSections.B.HPlace K F} {z : F} {α β : K} (h1 : Val V z α) (h2 : Val V z β) : α = β := by
  by_contra hne
  have e : algebraMap K F (α - β) = (z - algebraMap K F β) - (z - algebraMap K F α) := by
    rw [map_sub]; ring
  have h3 : V.1.valuation (algebraMap K F (α - β)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt h2 h1)
  rw [cval V (sub_ne_zero.2 hne)] at h3
  exact lt_irrefl _ h3

theorem add {V : PadicSections.B.HPlace K F} {z w : F} {α β : K} (h1 : Val V z α) (h2 : Val V w β) :
    Val V (z + w) (α + β) := by
  unfold Val at *
  have e : z + w - algebraMap K F (α + β) = (z - algebraMap K F α) + (w - algebraMap K F β) := by
    rw [map_add]; ring
  rw [e]; exact lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt h1 h2)

theorem neg {V : PadicSections.B.HPlace K F} {z : F} {α : K} (h1 : Val V z α) : Val V (-z) (-α) := by
  unfold Val at *
  have e : -z - algebraMap K F (-α) = -(z - algebraMap K F α) := by rw [map_neg]; ring
  rw [e, Valuation.map_neg]; exact h1

theorem sub {V : PadicSections.B.HPlace K F} {z w : F} {α β : K} (h1 : Val V z α) (h2 : Val V w β) :
    Val V (z - w) (α - β) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact add h1 (neg h2)

theorem mul {V : PadicSections.B.HPlace K F} {z w : F} {α β : K} (h1 : Val V z α) (h2 : Val V w β) :
    Val V (z * w) (α * β) := by
  unfold Val at *
  have e : z * w - algebraMap K F (α * β) = (z - algebraMap K F α) * w +
      algebraMap K F α * (w - algebraMap K F β) := by rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.1.valuation_le_one_iff _).2 (mem h2))) h1
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (cle V α)) h2

theorem one_of {V : PadicSections.B.HPlace K F} {z : F} {α : K} (h : Val V z α) (hα : α ≠ 0) :
    V.1.valuation z = 1 := by
  have e : z = algebraMap K F α + (z - algebraMap K F α) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [cval V hα]; exact h), cval V hα]

theorem inv {V : PadicSections.B.HPlace K F} {z : F} {α : K} (h : Val V z α) (hα : α ≠ 0) :
    Val V z⁻¹ α⁻¹ := by
  have h1 := one_of h hα
  have hz : z ≠ 0 := by rintro rfl; simp at h1
  have ha : algebraMap K F α ≠ 0 := by simpa using hα
  have hc := cval V hα
  unfold Val at *
  have e : z⁻¹ - algebraMap K F α⁻¹ = -(z - algebraMap K F α) * z⁻¹ * (algebraMap K F α)⁻¹ := by
    rw [map_inv₀]; field_simp; ring
  rw [e]
  simp only [map_mul, Valuation.map_neg, map_inv₀, h1, hc, inv_one, mul_one]
  exact h

end PlaceFunctionValue
end K
end PadicSections

end
