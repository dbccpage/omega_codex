import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem linearIndependent_over_adjoin_transcendental {k K E : Type} [Field k] [Field K] [Field E] [Algebra k K] [Algebra K E]
    [Algebra k E] [IsScalarTower k K E] {x : E} (hx : Transcendental K x) {ι : Type}
    (c : ι → K) (hc : LinearIndependent k c) :
    LinearIndependent (IntermediateField.adjoin k ({x} : Set E)) (fun i => algebraMap K E (c i)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have rep : ∀ j, ∃ r q : k[X], aeval x q ≠ 0 ∧ (g j : E) * aeval x q = aeval x r := by
    intro j
    obtain ⟨r, q, h⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) (α := x) (g j : E)).1 (g j).2
    by_cases hq : aeval x q = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [h, hq, div_zero]; simp
    · exact ⟨r, q, hq, by rw [h, div_mul_cancel₀ _ hq]⟩
  choose r q hq hgq using rep
  have hD : (∏ j ∈ s, aeval x (q j)) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => hq j)
  let h : ι → k[X] := fun j => r j * ∏ l ∈ s.erase j, q l
  have hgD : ∀ j ∈ s, (g j : E) * (∏ l ∈ s, aeval x (q l)) = aeval x (h j) := by
    intro j hj
    rw [← Finset.mul_prod_erase s _ hj]
    simp only [h, map_mul, map_prod]
    rw [← mul_assoc, hgq]
  have hsum : ∑ j ∈ s, aeval x (h j) * algebraMap K E (c j) = 0 := by
    calc _ = ∑ j ∈ s, (∏ l ∈ s, aeval x (q l)) * ((g j : E) * algebraMap K E (c j)) :=
          Finset.sum_congr rfl (fun j hj => by rw [← hgD j hj]; ring)
      _ = (∏ l ∈ s, aeval x (q l)) * ∑ j ∈ s, g j • algebraMap K E (c j) := by
          rw [Finset.mul_sum]; rfl
      _ = 0 := by rw [hg, mul_zero]
  have hH : aeval x (∑ j ∈ s, (h j).map (algebraMap k K) * Polynomial.C (c j)) = 0 := by
    simp only [map_sum, map_mul, Polynomial.aeval_map_algebraMap, Polynomial.aeval_C]
    exact hsum
  have hH0 : (∑ j ∈ s, (h j).map (algebraMap k K) * Polynomial.C (c j)) = 0 := by
    by_contra hne
    exact hx ⟨_, hne, hH⟩
  have hcoef : ∀ n, ∀ j ∈ s, (h j).coeff n = 0 := by
    intro n
    have h1 := congrArg (fun P => P.coeff n) hH0
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_mul_C, Polynomial.coeff_map,
      Polynomial.coeff_zero] at h1
    exact (linearIndependent_iff'.1 hc) s (fun j => (h j).coeff n)
      (by simpa [Algebra.smul_def] using h1)
  have hh : h i = 0 := Polynomial.ext (fun n => by simp [hcoef n i hi])
  have h2 : (g i : E) * (∏ l ∈ s, aeval x (q l)) = 0 := by rw [hgD i hi, hh, map_zero]
  exact Subtype.ext ((mul_eq_zero.1 h2).resolve_right hD)

end G
end PadicSections
