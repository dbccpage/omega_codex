import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityGlobal.FrobeniusDivisor
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityGlobal.ConstantExtensionUniformizer
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.LinearCombination
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem valuation_constantExtension_eq_one_of_placeOver {p : ℕ} {x : B.HPlace ka K} {P : ValuationSubring (constantExtensionSubfield p K)}
    (hP : constantExtensionPlaceOver x P) {a : K} (ha : x.1.valuation a = 1) :
    P.valuation (⟨algebraMap K (Cl K) a, constantExtensionSubfield_K a⟩ : constantExtensionSubfield p K) = 1 := by
  have e : (P.comap (toConstantExtension p K)).valuation a = (P.comap (toConstantExtension p K)).valuation 1 := by
    rw [comap_toConstantExtension_eq_of_placeOver hP, ha, map_one]
  have := valuation_map_eq_of_valuation_comap_eq _ P e
  rw [map_one, map_one] at this
  exact this

theorem placesAbove_reciprocity_one_aux {p : ℕ} {x : B.HPlace ka K}
    (P : letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K))
    (hP : constantExtensionPlaceOver x P.1) {a : K} (ha : x.1.valuation (a - 1) < 1) :
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    PadicSections.V.IsValueAtPlace P (⟨algebraMap K (Cl K) a, constantExtensionSubfield_K a⟩ : constantExtensionSubfield p K) 1 := by
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  unfold PadicSections.V.IsValueAtPlace
  rw [map_one]
  have := (valuation_comap_lt_one_iff_map₃ (toConstantExtension p K) P.1 (a - 1)).1 (by rw [comap_toConstantExtension_eq_of_placeOver hP]; exact ha)
  rw [map_sub, map_one] at this
  exact this

theorem exists_value_ne_zero_of_valuation_eq_one {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : B.IsFunField k F) (P : B.HPlace k F) {f : F} (hf : P.1.valuation f = 1) :
    ∃ c : k, PadicSections.V.IsValueAtPlace P f c ∧ c ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_const_valuation_sub_lt_one₂ P (PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF P) f hf.le
  refine ⟨c, hc, fun h0 => ?_⟩
  rw [h0, map_zero, sub_zero, hf] at hc
  exact lt_irrefl _ hc

theorem eq_ediv_sub_mul_ediv_of_mul_add_mul_eq {n q U HP HQ : ℤ} (hn : n ≠ 0) (h : n * U + q * HP = HQ) (hP : n ∣ HP)
    (hQ : n ∣ HQ) : U = HQ / n - q * (HP / n) := by
  obtain ⟨a, rfl⟩ := hP
  obtain ⟨b, rfl⟩ := hQ
  rw [Int.mul_ediv_cancel_left _ hn, Int.mul_ediv_cancel_left _ hn]
  apply mul_left_cancel₀ hn
  linear_combination h

theorem constantExtensionPlaceOver_galois_iff {p : ℕ} [Finite ka] (ph : GK K) (x : B.HPlace ka K)
    (Q : letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)) :
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    (constantExtensionPlaceOver x (B.HPlace.push (constantExtAut ph) Q).1 ↔ constantExtensionPlaceOver x Q.1) := by
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  obtain ⟨x0, h0⟩ := constantExtDivisor_over (ka := ka) Q
  have h1 := constantExtAutDivisor_over ph h0
  constructor
  · intro h a
    rw [h0 a, ← h1 a]
    exact h a
  · intro h a
    rw [h1 a, ← h0 a]
    exact h a

end FunctionFieldLFunctionRoots
end G
end PadicSections
