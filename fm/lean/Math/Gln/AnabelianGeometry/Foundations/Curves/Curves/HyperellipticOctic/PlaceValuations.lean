import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.PlaceStatements

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

def HyperellipticAffinePoints (f : K[X]) : Set (K × K) := {q | q.2 ^ 2 = f.eval q.1}

def HasPlaceAtAffinePoints {f : K[X]} (C : KCurve K F f) : Prop := ∀ q ∈ HyperellipticAffinePoints f, ∃ V, C.IsFirstChartPoint V q.1 q.2

def GPtUniq {f : K[X]} (C : KCurve K F f) : Prop :=
  ∀ q ∈ HyperellipticAffinePoints f, ∀ V W : B.HPlace K F, C.IsFirstChartPoint V q.1 q.2 → C.IsFirstChartPoint W q.1 q.2 → V = W

def HasUniquePlacesAtInfinity {f : K[X]} (C : KCurve K F f) : Prop := ∀ w : K, w ^ 2 = 1 →
  (∃ V, C.IsSecondChartPoint 3 V 0 w) ∧ ∀ V W : B.HPlace K F, C.IsSecondChartPoint 3 V 0 w → C.IsSecondChartPoint 3 W 0 w → V = W

def GCover {f : K[X]} (C : KCurve K F f) : Prop := ∀ V : B.HPlace K F,
  (∃ q ∈ HyperellipticAffinePoints f, C.IsFirstChartPoint V q.1 q.2) ∨ ∃ w : K, w ^ 2 = 1 ∧ C.IsSecondChartPoint 3 V 0 w

def HasCoordinateUniformizers {f : K[X]} (C : KCurve K F f) : Prop :=
  (∀ q ∈ HyperellipticAffinePoints f, ∀ V, C.IsFirstChartPoint V q.1 q.2 → q.2 ≠ 0 →
    B.IsUnif V (C.x - algebraMap K F q.1)) ∧
  (∀ q ∈ HyperellipticAffinePoints f, ∀ V, C.IsFirstChartPoint V q.1 q.2 → q.2 = 0 → B.IsUnif V C.y) ∧
  (∀ w : K, w ^ 2 = 1 → ∀ V, C.IsSecondChartPoint 3 V 0 w → B.IsUnif V C.x⁻¹)

def GPlaces : Prop := ∀ (K F : Type u) [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  (f : K[X]), (2 : K) ≠ 0 → f.Monic → Squarefree f → f.natDegree = 8 → ∀ C : KCurve K F f,
    HasPlaceAtAffinePoints C ∧ GPtUniq C ∧ HasUniquePlacesAtInfinity C ∧ GCover C ∧ HasCoordinateUniformizers C

theorem valuation_const_le_one₃ (V : B.HPlace K F) (c : K) : V.1.valuation (algebraMap K F c) ≤ 1 :=
  (V.1.valuation_le_one_iff _).2 (V.2.1 c)

theorem valuation_lt_one_or_of_mul_lt_one {V : B.HPlace K F} {a b : F} (ha : V.1.valuation a ≤ 1)
    (hb : V.1.valuation b ≤ 1) (h : V.1.valuation (a * b) < 1) :
    V.1.valuation a < 1 ∨ V.1.valuation b < 1 := by
  by_contra hc
  push Not at hc
  rw [map_mul, le_antisymm ha hc.1, le_antisymm hb hc.2, one_mul] at h
  exact lt_irrefl _ h

theorem valuation_const_eq_one_of_ne_zero₅ (V : B.HPlace K F) {c : K} (hc : c ≠ 0) :
    V.1.valuation (algebraMap K F c) = 1 := by
  rcases eq_or_lt_of_le (valuation_const_le_one₃ V c) with h | h
  · exact h
  · exfalso
    have h3 : V.1.valuation (algebraMap K F c * algebraMap K F c⁻¹) < 1 := by
      rw [map_mul]; exact mul_lt_one_of_lt_of_le h (valuation_const_le_one₃ V c⁻¹)
    rw [← map_mul, mul_inv_cancel₀ hc, map_one, map_one] at h3
    exact lt_irrefl _ h3

theorem const_eq_zero_of_valuation_lt_one₇ (V : B.HPlace K F) {c : K} (h : V.1.valuation (algebraMap K F c) < 1) :
    c = 0 := by
  by_contra hc
  rw [valuation_const_eq_one_of_ne_zero₅ V hc] at h
  exact lt_irrefl _ h

theorem mem_place_of_sq_mem (V : B.HPlace K F) {z : F} (h : z ^ 2 ∈ V.1) : z ∈ V.1 := by
  by_contra hz
  rw [← V.1.valuation_le_one_iff, not_le] at hz
  rw [← V.1.valuation_le_one_iff, map_pow] at h
  exact absurd h (not_le.2 (one_lt_pow₀ hz (by norm_num)))

theorem mem_place_of_sub_const_lt_one (V : B.HPlace K F) {z : F} {a : K}
    (h : V.1.valuation (z - algebraMap K F a) < 1) : z ∈ V.1 := by
  have h1 : z - algebraMap K F a ∈ V.1 := (V.1.valuation_le_one_iff _).1 h.le
  have h2 := add_mem h1 (V.2.1 a)
  rwa [sub_add_cancel] at h2

theorem aeval_mem_place_of_mem₄ (V : B.HPlace K F) {z : F} (hz : z ∈ V.1) (p : K[X]) :
    aeval z p ∈ V.1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (V.2.1 c) (pow_mem hz n)

theorem valuation_aeval_sub_const_eval_lt_one (V : B.HPlace K F) {z : F} {a : K} (hz : V.1.valuation (z - algebraMap K F a) < 1)
    (P : K[X]) : V.1.valuation (aeval z P - algebraMap K F (P.eval a)) < 1 := by
  have hd : (X - C a) * ((P - C (P.eval a)) /ₘ (X - C a)) = P - C (P.eval a) :=
    mul_divByMonic_eq_iff_isRoot.2 (by simp)
  have he := congrArg (aeval z) hd
  simp only [map_mul, map_sub, aeval_X, aeval_C] at he
  rw [← he, map_mul]
  exact mul_lt_one_of_lt_of_le hz ((V.1.valuation_le_one_iff _).2
    (aeval_mem_place_of_mem₄ V (mem_place_of_sub_const_lt_one V hz) _))

end K
end PadicSections

end
