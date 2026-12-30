import Mathlib

namespace PadicSections
namespace G

open Polynomial

variable (PP : ValuationSubring (AlgebraicClosure ℚ))

theorem isAlgClosed_residueField_algebraicClosure_rat : IsAlgClosed (IsLocalRing.ResidueField PP) := by
  apply IsAlgClosed.of_exists_root
  intro f hf hirr
  obtain ⟨g, hgmap, hgdeg, hgmon⟩ := lifts_and_degree_eq_and_monic
    (mem_lifts_of_surjective IsLocalRing.residue_surjective f) hf
  have hdeg : (g.map (algebraMap PP (AlgebraicClosure ℚ))).degree ≠ 0 := by
    rw [hgmon.degree_map, hgdeg]
    exact (degree_pos_of_irreducible hirr).ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
  have hint : IsIntegral PP z := ⟨g, hgmon, by rwa [IsRoot, eval_map] at hz⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨IsLocalRing.residue PP y, ?_⟩
  have h0 : eval y g = 0 := by
    apply FaithfulSMul.algebraMap_injective PP (AlgebraicClosure ℚ)
    rw [map_zero, ← eval₂_hom, ← eval_map]
    exact hz
  rw [← hgmap, eval_map, eval₂_hom, h0, map_zero]
  
theorem charP_residueField_of_valuation_lt_one {p : ℕ} (hp : p.Prime)
    (hPP : PP.valuation (p : AlgebraicClosure ℚ) < 1) :
    CharP (IsLocalRing.ResidueField PP) p := by
  rw [CharP.charP_iff_prime_eq_zero hp]
  have hm : ((p : PP)) ∈ IsLocalRing.maximalIdeal PP := by
    rw [ValuationSubring.valuation_lt_one_iff]; simpa using hPP
  have := (IsLocalRing.residue_eq_zero_iff _).mpr hm
  simpa using this

theorem mem_valuationSubring_of_pow_eq_one₂ (x : AlgebraicClosure ℚ) {n : ℕ} (hn : n ≠ 0) (h : x ^ n = 1) :
    x ∈ PP := by
  have hint : IsIntegral PP x := ⟨X ^ n - C 1, monic_X_pow_sub_C _ hn, by simp [h]⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact y.2

theorem rootOfUnity_eq_of_residue_eq {n : ℕ} (hn : ((n : IsLocalRing.ResidueField PP)) ≠ 0) (a b : PP)
    (ha : a ^ n = 1) (hb : b ^ n = 1)
    (hab : IsLocalRing.residue PP a = IsLocalRing.residue PP b) : a = b := by
  by_contra hne
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hbinv : b * b ^ (n - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0), hb]
  set z := a * b ^ (n - 1) with hzdef
  have hz : z ^ n = 1 := by
    rw [hzdef, mul_pow, ← pow_mul, mul_comm (n - 1) n, pow_mul, hb, one_pow, ha, one_mul]
  have hz1 : z ≠ 1 := by
    intro h1; apply hne
    calc a = a * (b * b ^ (n - 1)) := by rw [hbinv, mul_one]
      _ = z * b := by rw [hzdef]; ring
      _ = b := by rw [h1, one_mul]
  have hres : IsLocalRing.residue PP z = 1 := by
    rw [hzdef, map_mul, hab, ← map_mul, hbinv, map_one]
  have hsum : ∑ i ∈ Finset.range n, z ^ i = 0 := by
    have h := geom_sum_mul z n
    rw [hz, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hz1)
  have := congrArg (IsLocalRing.residue PP) hsum
  rw [map_sum, map_zero] at this
  simp [hres] at this
  exact hn this

end G
end PadicSections
