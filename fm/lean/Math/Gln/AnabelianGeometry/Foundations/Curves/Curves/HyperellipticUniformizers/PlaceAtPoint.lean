import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

def IsPlaceAtPoint (X0 Y0 : F) (V : PadicSections.B.HPlace K F) (a b : K) : Prop :=
  V.1.valuation (X0 - algebraMap K F a) < 1 ∧ V.1.valuation (Y0 - algebraMap K F b) < 1

def IsUnitAtPoint (X0 Y0 : F) (a b : K) (u : F) : Prop :=
  ∀ V : PadicSections.B.HPlace K F, IsPlaceAtPoint X0 Y0 V a b → V.1.valuation u = 1

theorem isUnitAtPoint_mul {X0 Y0 : F} {a b : K} {u w : F} (hu : IsUnitAtPoint X0 Y0 a b u)
    (hw : IsUnitAtPoint X0 Y0 a b w) : IsUnitAtPoint X0 Y0 a b (u * w) := fun V hV => by
  rw [map_mul, hu V hV, hw V hV, one_mul]

theorem isUnitAtPoint_inv {X0 Y0 : F} {a b : K} {u : F} (hu : IsUnitAtPoint X0 Y0 a b u) :
    IsUnitAtPoint X0 Y0 a b u⁻¹ := fun V hV => by
  rw [map_inv₀, hu V hV, inv_one]

theorem isUnitAtPoint_one {X0 Y0 : F} {a b : K} : IsUnitAtPoint X0 Y0 a b 1 := fun V _ => by simp

theorem valuation_algebraMap_eq_one₂ (V : PadicSections.B.HPlace K F) (c : K) (hc : c ≠ 0) :
    V.1.valuation (algebraMap K F c) = 1 := by
  have h1 : V.1.valuation (algebraMap K F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap K F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have h3 : V.1.valuation (algebraMap K F c) * V.1.valuation (algebraMap K F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = V.1.valuation (algebraMap K F c) * V.1.valuation (algebraMap K F c⁻¹) := h3.symm
    _ ≤ V.1.valuation (algebraMap K F c) * 1 := mul_le_mul_right h2 _
    _ = _ := mul_one _

theorem aeval_mem_place₆ (V : PadicSections.B.HPlace K F) {z : F} (hz : z ∈ V.1) (Q : K[X]) :
    aeval z Q ∈ V.1 := by
  induction Q using Polynomial.induction_on with
  | C c => simpa using V.2.1 c
  | add p q hp hq => simpa using V.1.add_mem _ _ hp hq
  | monomial n c _ =>
    simp only [map_mul, map_pow, aeval_C, aeval_X]
    exact V.1.mul_mem _ _ (V.2.1 c) (V.1.pow_mem hz _)

theorem valuation_mul_lt_one_of_mem_place (V : PadicSections.B.HPlace K F) {m s : F} (hm : V.1.valuation m < 1) (hs : s ∈ V.1) :
    V.1.valuation (m * s) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.1.valuation_le_one_iff _).2 hs)) hm

theorem mem_place_of_congr_const (V : PadicSections.B.HPlace K F) {X0 : F} {a : K}
    (h : V.1.valuation (X0 - algebraMap K F a) < 1) : X0 ∈ V.1 := by
  have : X0 = (X0 - algebraMap K F a) + algebraMap K F a := by ring
  rw [this]
  exact V.1.add_mem _ _ ((V.1.valuation_le_one_iff _).1 h.le) (V.2.1 a)

theorem valuation_aeval_sub_eval_lt_one₅ (V : PadicSections.B.HPlace K F) {X0 : F} {a : K}
    (h : V.1.valuation (X0 - algebraMap K F a) < 1) (Q : K[X]) :
    V.1.valuation (aeval X0 Q - algebraMap K F (Q.eval a)) < 1 := by
  obtain ⟨Q2, hQ2⟩ := (X_sub_C_dvd_sub_C_eval : X - C a ∣ Q - C (Q.eval a))
  have e : aeval X0 Q - algebraMap K F (Q.eval a) = (X0 - algebraMap K F a) * aeval X0 Q2 := by
    have := congrArg (aeval X0) hQ2
    simpa [map_sub, map_mul, aeval_C, aeval_X] using this
  rw [e]
  exact valuation_mul_lt_one_of_mem_place V h (aeval_mem_place₆ V (mem_place_of_congr_const V h) Q2)
