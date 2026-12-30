import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Defs
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.Statement
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.ConstantValuations
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k K₁ : Type} [Field k] [Field K₁] [Algebra k K₁]

theorem valuation_le_one_of_vValAt {P : HPlace k K₁} {c : K₁} {a : k} (h : VValAt P c a) :
    P.1.valuation c ≤ 1 := by
  have e : c = (c - algebraMap k K₁ a) + algebraMap k K₁ a := by ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le h.le (hPlace_valuation_algebraMap_le_one P a))

theorem vValAt_unique {P : HPlace k K₁} {c : K₁} {a b : k} (ha : VValAt P c a)
    (hb : VValAt P c b) : a = b := by
  by_contra hne
  have h1 : P.1.valuation (algebraMap k K₁ (a - b)) = 1 := hPlace_valuation_algebraMap_eq_one P (sub_ne_zero.2 hne)
  have e : algebraMap k K₁ (a - b) = (c - algebraMap k K₁ b) - (c - algebraMap k K₁ a) := by
    rw [map_sub]; ring
  have h2 : P.1.valuation (algebraMap k K₁ (a - b)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb ha)
  rw [h1] at h2
  exact lt_irrefl _ h2

theorem vValAt_algebraMap (P : HPlace k K₁) (a : k) : VValAt P (algebraMap k K₁ a) a := by
  unfold VValAt; simp

theorem vValAt_zero (P : HPlace k K₁) : VValAt P 0 0 := by
  unfold VValAt; simp

theorem vValAt_add {P : HPlace k K₁} {c c' : K₁} {a a' : k} (h : VValAt P c a)
    (h' : VValAt P c' a') : VValAt P (c + c') (a + a') := by
  unfold VValAt at *
  have e : c + c' - algebraMap k K₁ (a + a') = (c - algebraMap k K₁ a) + (c' - algebraMap k K₁ a') := by
    rw [map_add]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h h')

theorem vValAt_mul {P : HPlace k K₁} {c c' : K₁} {a a' : k} (h : VValAt P c a)
    (h' : VValAt P c' a') : VValAt P (c * c') (a * a') := by
  have hc := valuation_le_one_of_vValAt h
  unfold VValAt at *
  have e : c * c' - algebraMap k K₁ (a * a') =
      c * (c' - algebraMap k K₁ a') + algebraMap k K₁ a' * (c - algebraMap k K₁ a) := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) h'
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hPlace_valuation_algebraMap_le_one P a')) h

theorem vValAt_sum {ι : Type} {P : HPlace k K₁} (s : Finset ι) (c : ι → K₁) (a : ι → k)
    (h : ∀ i ∈ s, VValAt P (c i) (a i)) : VValAt P (∑ i ∈ s, c i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using vValAt_zero P
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact vValAt_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem exists_vValAt_of_valuation_le_one [IsAlgClosed k] (hF : IsFunField k K₁) (P : HPlace k K₁) {c : K₁}
    (hc : P.1.valuation c ≤ 1) : ∃ a : k, VValAt P c a :=
  degreeOnePlace_res P (PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF P) c ((P.1.valuation_le_one_iff c).1 hc)

end G
end PadicSections

end
