import Mathlib

namespace PadicSections
namespace G

open Polynomial

theorem isAlgebraic_of_root_of_isAlgebraic_coeff {K k : Type} [Field K] [Field k] [Algebra K k] (P : k[X]) (hP : P ≠ 0)
    (hc : ∀ i, IsAlgebraic K (P.coeff i)) (x : k) (hx : aeval x P = 0) : IsAlgebraic K x := by
  let L := algebraicClosure K k
  have hl : P ∈ Polynomial.lifts (algebraMap L k) :=
    (lifts_iff_coeff_lifts P).2 fun n => ⟨⟨P.coeff n, mem_algebraicClosure_iff.2 (hc n)⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := Polynomial.mem_lifts P |>.1 hl
  have hL : IsAlgebraic L x := by
    refine ⟨Q, ?_, ?_⟩
    · rintro rfl
      rw [Polynomial.map_zero] at hQ
      exact hP hQ.symm
    · rw [aeval_def, ← eval_map, hQ]
      rw [aeval_def] at hx
      simpa using hx
  exact hL.restrictScalars (R := K)

theorem frobenius_exists_pow_char_pow_eq_self_of_isAlgebraic {K k : Type} [Field K] [Fintype K] [Field k] [Algebra K k] (p : ℕ)
    [CharP K p] (x : k) (hx : IsAlgebraic K x) : ∃ N : ℕ, 1 ≤ N ∧ x ^ (p ^ N) = x := by
  let K1 := IntermediateField.adjoin K ({x} : Set k)
  have : FiniteDimensional K K1 := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  have : Finite K1 := Module.finite_of_finite K
  have : Fintype K1 := Fintype.ofFinite K1
  have : CharP K1 p := charP_of_injective_algebraMap (algebraMap K K1).injective p
  obtain ⟨n, -, hn⟩ := FiniteField.card K1 p
  have h := FiniteField.pow_card (⟨x, IntermediateField.mem_adjoin_simple_self K x⟩ : K1)
  rw [hn] at h
  refine ⟨n, n.pos, ?_⟩
  have := congrArg (algebraMap K1 k) h
  simpa using this

end G
end PadicSections
