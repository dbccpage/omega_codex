import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.CharacterSumVanishesKey

namespace PadicSections
namespace G

variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Fintype F] [CharP F p]
  [Algebra (ZMod p) F] (PP : ValuationSubring (AlgebraicClosure ℚ))
  [Algebra (ZMod p) (IsLocalRing.ResidueField PP)] [CharP (IsLocalRing.ResidueField PP) p]
  (τ : F →ₐ[ZMod p] IsLocalRing.ResidueField PP) {ζ : PP}

theorem HhpSumsKeyB_S (hq : Fintype.card F = p ^ 2) (hp2 : p ≠ 2) (hζ : IsPrimitiveRoot ζ p) :
    ∃ u : PP, ∑ x : F, ζ ^ (Algebra.trace (ZMod p) F (x ^ 2 + x)).val * InvTeichmullerCharacter PP τ.toRingHom x
      = (ζ - 1) * u ∧ IsLocalRing.residue PP u ≠ 0 := by
  obtain ⟨C, hC⟩ := exists_sum_one_add_pow_mul_eq_add_sq_mul (ζ - 1) (fun x : F => (Algebra.trace (ZMod p) F (x ^ 2 + x)).val)
    (InvTeichmullerCharacter PP τ.toRingHom)
  simp only [add_sub_cancel] at hC
  rw [HhpSumsKey_chisum PP τ hp2, zero_add] at hC
  refine ⟨∑ x : F, (((Algebra.trace (ZMod p) F (x ^ 2 + x)).val : ℕ) : PP) * InvTeichmullerCharacter PP τ.toRingHom x +
    (ζ - 1) * C, by rw [hC]; ring, ?_⟩
  rw [map_add, map_mul, HhpSumsKey_res PP hζ, zero_mul, add_zero,
    residue_sum_trace_mul_invTeichmullerCharacter PP τ hq (fun x => x ^ 2 + x), sum_sq_add_self_add_pow_mul_inv hq hp2]
  simp

theorem HhpSumsKeyB_G (hq : Fintype.card F = p ^ 2) (hp2 : p ≠ 2) (hζ : IsPrimitiveRoot ζ p) :
    ∃ b : PP, ∑ x : F, ζ ^ (Algebra.trace (ZMod p) F (-2 * x)).val * InvTeichmullerCharacter PP τ.toRingHom x
      = (ζ - 1) * b ∧ IsLocalRing.residue PP b ≠ 0 := by
  obtain ⟨C, hC⟩ := exists_sum_one_add_pow_mul_eq_add_sq_mul (ζ - 1) (fun x : F => (Algebra.trace (ZMod p) F (-2 * x)).val)
    (InvTeichmullerCharacter PP τ.toRingHom)
  simp only [add_sub_cancel] at hC
  rw [HhpSumsKey_chisum PP τ hp2, zero_add] at hC
  refine ⟨∑ x : F, (((Algebra.trace (ZMod p) F (-2 * x)).val : ℕ) : PP) * InvTeichmullerCharacter PP τ.toRingHom x +
    (ζ - 1) * C, by rw [hC]; ring, ?_⟩
  rw [map_add, map_mul, HhpSumsKey_res PP hζ, zero_mul, add_zero,
    residue_sum_trace_mul_invTeichmullerCharacter PP τ hq (fun x => -2 * x), sum_neg_two_mul_add_pow_mul_inv hq hp2, map_ofNat]
  exact HhpSumsKey_two (F := IsLocalRing.ResidueField PP) hp2

theorem HhpSumsKeyB_Q (hq : Fintype.card F = p ^ 2) (hp2 : p ≠ 2) (hζ : IsPrimitiveRoot ζ p) :
    ∃ a : PP, ∑ s : F, ζ ^ (Algebra.trace (ZMod p) F (s ^ 2 + s)).val = (ζ - 1) ^ 2 * a := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have h9 : 2 * p + 1 < p ^ 2 := by nlinarith
  obtain ⟨C, hC⟩ := exists_sum_one_add_pow_mul_eq_add_sq_mul (ζ - 1) (fun s : F => (Algebra.trace (ZMod p) F (s ^ 2 + s)).val) (fun _ => (1 : PP))
  simp only [add_sub_cancel, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hq]
    at hC
  obtain ⟨e, he⟩ := HhpSumsKey_p PP hζ
  have hs2 : ∑ s : F, s ^ 2 = 0 := FiniteField.sum_pow_lt_card_sub_one F 2 (by rw [hq]; omega)
  have hs1 : ∑ s : F, s = 0 := by
    simpa using FiniteField.sum_pow_lt_card_sub_one F 1 (by rw [hq]; omega)
  have hdvd : p ∣ ∑ s : F, (Algebra.trace (ZMod p) F (s ^ 2 + s)).val := by
    rw [← CharP.cast_eq_zero_iff (ZMod p) p, Nat.cast_sum]
    simp_rw [ZMod.natCast_zmod_val]
    rw [← map_sum, Finset.sum_add_distrib, hs2, hs1, add_zero, map_zero]
  obtain ⟨m, hm⟩ := hdvd
  have hcast : ∑ s : F, (((Algebra.trace (ZMod p) F (s ^ 2 + s)).val : ℕ) : PP) = (p : PP) * m := by
    rw [← Nat.cast_sum, hm]; push_cast; ring
  refine ⟨e ^ 2 + e * m + C, ?_⟩
  rw [hC, hcast]; push_cast; rw [he]; ring

theorem HhpSumsKeyB_Gne (hq : Fintype.card F = p ^ 2) (hp2 : p ≠ 2) (hζ : IsPrimitiveRoot ζ p) :
    ∑ x : F, ζ ^ (Algebra.trace (ZMod p) F (-2 * x)).val * InvTeichmullerCharacter PP τ.toRingHom x ≠ 0 := by
  obtain ⟨b, hb, hb0⟩ := HhpSumsKeyB_G PP τ hq hp2 hζ
  rw [hb]
  refine mul_ne_zero (sub_ne_zero.mpr (hζ.ne_one hp.out.one_lt)) ?_
  rintro rfl; exact hb0 (map_zero _)

theorem HhpSumsKeyB_main (hq : Fintype.card F = p ^ 2) (hp2 : p ≠ 2) (hζ : IsPrimitiveRoot ζ p)
    (r : PP) :
    (∑ x : F, ζ ^ (Algebra.trace (ZMod p) F (x ^ 2 + x)).val * InvTeichmullerCharacter PP τ.toRingHom x) ^ 2 ≠
      ((∑ s : F, ζ ^ (Algebra.trace (ZMod p) F (s ^ 2 + s)).val) *
        ∑ x : F, ζ ^ (Algebra.trace (ZMod p) F (-2 * x)).val * InvTeichmullerCharacter PP τ.toRingHom x) * r := by
  obtain ⟨u, hu, hu0⟩ := HhpSumsKeyB_S PP τ hq hp2 hζ
  obtain ⟨a, ha⟩ := HhpSumsKeyB_Q PP (F := F) hq hp2 hζ
  obtain ⟨b, hb, -⟩ := HhpSumsKeyB_G PP τ hq hp2 hζ
  intro h
  rw [hu, ha, hb] at h
  have hπ : ζ - 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp.out.one_lt)
  have h2 : (ζ - 1) ^ 2 * (u ^ 2 - (ζ - 1) * (a * b * r)) = 0 := by linear_combination h
  have h3 : u ^ 2 = (ζ - 1) * (a * b * r) := by
    have := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hπ); linear_combination this
  apply hu0
  have := congrArg (IsLocalRing.residue PP) h3
  rw [map_pow, map_mul, HhpSumsKey_res PP hζ, zero_mul] at this
  exact (pow_eq_zero_iff two_ne_zero).mp this

end G
end PadicSections
