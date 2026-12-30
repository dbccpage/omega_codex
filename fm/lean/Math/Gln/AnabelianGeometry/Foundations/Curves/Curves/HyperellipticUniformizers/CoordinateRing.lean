import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticUniformizers.PlaceAtPoint

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem valuation_add_eq_one_of_lt_one (V : PadicSections.B.HPlace K F) {u s : F} (hu : V.1.valuation u = 1)
    (hs : V.1.valuation s < 1) : V.1.valuation (u + s) = 1 := by
  rw [V.1.valuation.map_add_eq_of_lt_left (by rw [hu]; exact hs), hu]

theorem isUnitAtPoint_poly {X0 Y0 : F} {a b : K} (Q : K[X]) (hQ : Q.eval a ≠ 0) :
    IsUnitAtPoint X0 Y0 a b (aeval X0 Q) := fun V hV => by
  have e : aeval X0 Q = algebraMap K F (Q.eval a) + (aeval X0 Q - algebraMap K F (Q.eval a)) := by
    ring
  rw [e]
  exact valuation_add_eq_one_of_lt_one V (valuation_algebraMap_eq_one₂ V _ hQ) (valuation_aeval_sub_eval_lt_one₅ V hV.1 Q)

theorem valuation_sub_value_lt_one_of_isPlaceAtPoint {X0 Y0 : F} {a b : K} (V : PadicSections.B.HPlace K F) (hV : IsPlaceAtPoint X0 Y0 V a b)
    (A B : K[X]) : V.1.valuation (aeval X0 A + aeval X0 B * Y0 -
      algebraMap K F (A.eval a + B.eval a * b)) < 1 := by
  have e : aeval X0 A + aeval X0 B * Y0 - algebraMap K F (A.eval a + B.eval a * b) =
      (aeval X0 A - algebraMap K F (A.eval a)) + ((aeval X0 B - algebraMap K F (B.eval a)) * Y0 +
        (Y0 - algebraMap K F b) * algebraMap K F (B.eval a)) := by
    simp only [map_add, map_mul]; ring
  rw [e]
  have hY : Y0 ∈ V.1 := mem_place_of_congr_const V hV.2
  refine V.1.valuation.map_add_lt (valuation_aeval_sub_eval_lt_one₅ V hV.1 A) (V.1.valuation.map_add_lt ?_ ?_)
  · exact valuation_mul_lt_one_of_mem_place V (valuation_aeval_sub_eval_lt_one₅ V hV.1 B) hY
  · exact valuation_mul_lt_one_of_mem_place V hV.2 (V.2.1 _)

theorem isUnitAtPoint_of_value_ne_zero {X0 Y0 : F} {a b : K} (A B : K[X]) (h : A.eval a + B.eval a * b ≠ 0) :
    IsUnitAtPoint X0 Y0 a b (aeval X0 A + aeval X0 B * Y0) := fun V hV => by
  have e : aeval X0 A + aeval X0 B * Y0 = algebraMap K F (A.eval a + B.eval a * b) +
      (aeval X0 A + aeval X0 B * Y0 - algebraMap K F (A.eval a + B.eval a * b)) := by ring
  rw [e]
  exact valuation_add_eq_one_of_lt_one V (valuation_algebraMap_eq_one₂ V _ h) (valuation_sub_value_lt_one_of_isPlaceAtPoint V hV A B)

theorem exists_eq_aeval_add_aeval_mul_of_mem_adjoin {X0 Y0 : F} {P : K[X]} (heq : Y0 ^ 2 = aeval X0 P) {r : F}
    (hr : r ∈ Algebra.adjoin K ({X0, Y0} : Set F)) :
    ∃ A B : K[X], r = aeval X0 A + aeval X0 B * Y0 := by
  induction hr using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | rfl
    · exact ⟨X, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  | algebraMap c => exact ⟨C c, 0, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨A1, B1, rfl⟩ := hz
    obtain ⟨A2, B2, rfl⟩ := hw
    exact ⟨A1 + A2, B1 + B2, by simp only [map_add]; ring⟩
  | mul z w _ _ hz hw =>
    obtain ⟨A1, B1, rfl⟩ := hz
    obtain ⟨A2, B2, rfl⟩ := hw
    refine ⟨A1 * A2 + B1 * B2 * P, A1 * B2 + A2 * B1, ?_⟩
    simp only [map_add, map_mul]
    linear_combination (aeval X0 B1 * aeval X0 B2) * heq
