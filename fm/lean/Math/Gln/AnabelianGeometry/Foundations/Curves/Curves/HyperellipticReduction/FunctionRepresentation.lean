import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.QuadraticRepresentation
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.ValuationBasic

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticFunctionRepresentation

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem exists_poly_ratio_of_mem_adjoin (x : F) {A : F} (hA : A ∈ IntermediateField.adjoin K ({x} : Set F)) :
    ∃ P R : K[X], aeval x R ≠ 0 ∧ A * aeval x R = aeval x P := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K A).1 hA
  by_cases hs : aeval x s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  · exact ⟨r, s, hs, div_mul_cancel₀ _ hs⟩

theorem rep {f : K[X]} (C : KCurve K F f) (h : F) :
    ∃ P Q R : K[X], aeval C.x R ≠ 0 ∧ h * aeval C.x R = aeval C.x P + aeval C.x Q * C.y := by
  obtain ⟨A, hA, B, hB, rfl⟩ :=
    PlaceChartPoint.rep C (IntermediateField.mem_adjoin_simple_self K C.x) h
  obtain ⟨P1, R1, h1, e1⟩ := exists_poly_ratio_of_mem_adjoin C.x hA
  obtain ⟨P2, R2, h2, e2⟩ := exists_poly_ratio_of_mem_adjoin C.x hB
  refine ⟨P1 * R2, P2 * R1, R1 * R2, by rw [map_mul]; exact mul_ne_zero h1 h2, ?_⟩
  simp only [map_mul]
  rw [← e1, ← e2]
  ring

theorem isDivOf_const_mul₃ (D : PadicSections.B.HDiv K F) {h : F} (hD : PadicSections.B.IsDivOf K F h D) {c : K} (hc : c ≠ 0) :
    PadicSections.B.IsDivOf K F (algebraMap K F c * h) D := by
  intro V t ht
  rw [map_mul, PlaceChartPoint.cval V c hc, one_mul]
  exact hD V t ht

end HyperellipticFunctionRepresentation
end K
end PadicSections

end
