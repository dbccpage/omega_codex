import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.QuadraticRepresentation

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace PlaceChartPoint

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem frac {s a : F} (ha : a ∈ IntermediateField.adjoin K ({s} : Set F)) :
    ∃ P R : K[X], R ≠ 0 ∧ a * aeval s R = aeval s P := by
  obtain ⟨r, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K a).1 ha
  by_cases hq : aeval s q = 0
  · exact ⟨0, 1, one_ne_zero, by simp [hq]⟩
  · exact ⟨r, q, by rintro rfl; simp at hq, div_mul_cancel₀ _ hq⟩

theorem alg {f : K[X]} (C : KCurve K F f) {s h : F} (φ : K[X])
    (hx : C.x ∈ IntermediateField.adjoin K ({s} : Set F)) (hy : C.y ^ 2 = aeval s φ)
    (hh : Transcendental K h) : IsAlgebraic (IntermediateField.adjoin K ({h} : Set F)) s := by
  obtain ⟨A, hA, B, hB, hAB⟩ := rep C hx h
  obtain ⟨P1, R1, hR1, e1⟩ := frac hA
  obtain ⟨Q1, R2, hR2, e2⟩ := frac hB
  have key : (h * aeval s (R1 * R2) - aeval s (P1 * R2)) ^ 2 = aeval s ((Q1 * R1) ^ 2 * φ) := by
    simp only [map_mul, map_pow]
    rw [hAB, ← e1, ← e2, ← hy]
    ring
  set R := R1 * R2 with hRdef
  set P := P1 * R2
  set Q := Q1 * R1
  have hR : R ≠ 0 := mul_ne_zero hR1 hR2
  set M := IntermediateField.adjoin K ({h} : Set F)
  have hm : h ∈ M := IntermediateField.mem_adjoin_simple_self K h
  set hM : M := ⟨h, hm⟩
  set Ψ : M[X] := Polynomial.C (hM ^ 2) * (R ^ 2).map (algebraMap K M) -
    Polynomial.C (2 * hM) * (R * P).map (algebraMap K M) + (P ^ 2 - Q ^ 2 * φ).map (algebraMap K M)
  have hcoe : algebraMap M F hM = h := rfl
  refine ⟨Ψ, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun p : M[X] => algebraMap M F (p.coeff (R ^ 2).natDegree)) h0
    simp only [Ψ] at hc
    rw [coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_map, coeff_map, coeff_map,
      coeff_zero] at hc
    set r := (R ^ 2).coeff (R ^ 2).natDegree
    set t := (R * P).coeff (R ^ 2).natDegree
    set w := (P ^ 2 - Q ^ 2 * φ).coeff (R ^ 2).natDegree
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero,
      ← IsScalarTower.algebraMap_apply, hcoe] at hc
    have hr : r ≠ 0 := leadingCoeff_ne_zero.2 (pow_ne_zero 2 hR)
    apply hh
    refine ⟨Polynomial.C r * X ^ 2 - Polynomial.C (2 * t) * X + Polynomial.C w, ?_, ?_⟩
    · intro hq
      have := congrArg (fun p : K[X] => p.coeff 2) hq
      simp at this
      exact hr this
    · simp only [map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X]
      rw [← hc]
      simp only [map_ofNat]
      ring
  · have e : aeval s Ψ = (h * aeval s R - aeval s P) ^ 2 - aeval s (Q ^ 2 * φ) := by
      simp only [Ψ, map_add, map_sub, map_mul, aeval_C, aeval_map_algebraMap, map_pow,
        map_ofNat, hcoe]
      ring
    rw [e, key, sub_self]

end PlaceChartPoint
end K
end PadicSections

end
