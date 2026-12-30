import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace OmExR

open Polynomial

variable (p : ℕ) [Fact p.Prime]

abbrev OO : ValuationSubring (PadicAlgCl p) :=
  (Valued.v : Valuation (PadicAlgCl p) NNReal).valuationSubring

abbrev TeichmullerResidueField : Type := IsLocalRing.ResidueField (OO p)

theorem mem_padicIntegers_iff_norm_le_one₇ (x : PadicAlgCl p) : x ∈ OO p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
  simp

theorem res_eq_zero (a : OO p) :
    IsLocalRing.residue (OO p) a = 0 ↔ ‖(a : PadicAlgCl p)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one,
    PadicAlgCl.valuation_def, ← NNReal.coe_lt_coe]
  simp

theorem p_zero : ((p : ℕ) : TeichmullerResidueField p) = 0 := by
  rw [← map_natCast (IsLocalRing.residue (OO p)), res_eq_zero]
  have h1 := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
  rw [PadicAlgCl.valuation_p] at h1
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  push_cast
  rw [← h1]
  push_cast
  rw [one_div]
  exact inv_lt_one_of_one_lt₀ hp

instance charP : CharP (TeichmullerResidueField p) p :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (p_zero p)

end OmExR
end G
end PadicSections

namespace PadicSections
namespace G
namespace OmExR
open Polynomial
variable (p : ℕ) [Fact p.Prime]

theorem isAlgClosed : IsAlgClosed (TeichmullerResidueField p) := by
  refine IsAlgClosed.of_exists_root _ fun P hm hirr => ?_
  have hl : P ∈ Polynomial.lifts (IsLocalRing.residue (OO p)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact IsLocalRing.residue_surjective _
  obtain ⟨q, hqP, hqd, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hm
  have hdeg : (q.map (algebraMap (OO p) (PadicAlgCl p))).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (FaithfulSMul.algebraMap_injective _ _), hqd]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
  have hint : IsIntegral (OO p) z := ⟨q, hqm, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hz⟩
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := PadicAlgCl p)).1 hint
  refine ⟨IsLocalRing.residue (OO p) y, ?_⟩
  have hy : Polynomial.eval y q = 0 := by
    apply FaithfulSMul.algebraMap_injective (OO p) (PadicAlgCl p)
    rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
    exact hz
  rw [← hqP, Polynomial.eval_map, Polynomial.eval₂_at_apply, hy, map_zero]

end OmExR
end G
end PadicSections
