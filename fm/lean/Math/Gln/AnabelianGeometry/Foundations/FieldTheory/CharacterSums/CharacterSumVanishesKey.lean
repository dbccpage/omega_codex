import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.SumResidue
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.SecondOrderExpansion

namespace PadicSections
namespace G

variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Fintype F] [CharP F p]
  [Algebra (ZMod p) F] (PP : ValuationSubring (AlgebraicClosure ℚ))
  [Algebra (ZMod p) (IsLocalRing.ResidueField PP)] [CharP (IsLocalRing.ResidueField PP) p]
  (τ : F →ₐ[ZMod p] IsLocalRing.ResidueField PP) {ζ : PP}

omit [Fintype F] [Algebra (ZMod p) F] in
theorem HhpSumsKey_two (hp2 : p ≠ 2) : (2 : F) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : F) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff F p] at this
  have := Nat.le_of_dvd (by norm_num) this
  have := hp.out.two_le
  omega

omit [Fintype F] [CharP F p] [Algebra (ZMod p) F] [Algebra (ZMod p) (IsLocalRing.ResidueField PP)] in
theorem HhpSumsKey_res (hζ : IsPrimitiveRoot ζ p) : IsLocalRing.residue PP (ζ - 1) = 0 := by
  have h1 : (IsLocalRing.residue PP ζ) ^ p = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  have h2 : (IsLocalRing.residue PP ζ - 1) ^ p = 0 := by rw [sub_pow_char, h1, one_pow, sub_self]
  rw [map_sub, map_one]; exact pow_eq_zero_iff hp.out.ne_zero |>.mp h2

omit [Fintype F] [CharP F p] [Algebra (ZMod p) F] [CharP (IsLocalRing.ResidueField PP) p]
  [Algebra (ZMod p) (IsLocalRing.ResidueField PP)] in
theorem HhpSumsKey_p (hζ : IsPrimitiveRoot ζ p) : ∃ e : PP, (p : PP) = (ζ - 1) * e := by
  have h0 := hζ.geom_sum_eq_zero hp.out.one_lt
  obtain ⟨C, hC⟩ := exists_sum_one_add_pow_mul_eq_add_sq_mul (ζ - 1) (fun i : Fin p => (i : ℕ)) (fun _ => (1 : PP))
  rw [← Fin.sum_univ_eq_sum_range] at h0
  simp only [mul_one, add_sub_cancel, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hC
  rw [h0] at hC
  exact ⟨-(∑ i : Fin p, ((i : ℕ) : PP) + (ζ - 1) * C), by linear_combination -hC⟩

omit [Fintype F] [CharP (IsLocalRing.ResidueField PP) p] in
theorem HhpSumsKey_chisum (hp2 : p ≠ 2) [Fintype F] :
    ∑ x : F, InvTeichmullerCharacter PP τ.toRingHom x = 0 := by
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hc : InvTeichmullerCharacter PP τ.toRingHom (-1) ≠ 1 := by
    intro h
    have := eq_one_of_invTeichmullerCharacter_eq_one PP τ.toRingHom (-1) hm1 h
    apply HhpSumsKey_two (p := p) (F := F) hp2
    linear_combination -this
  have h : ∑ x : F, InvTeichmullerCharacter PP τ.toRingHom ((-1) * x) =
      ∑ x : F, InvTeichmullerCharacter PP τ.toRingHom x :=
    Fintype.sum_equiv (Equiv.mulLeft₀ (-1) hm1) _ _ (fun _ => rfl)
  simp_rw [invTeichmullerCharacter_mul, ← Finset.mul_sum] at h
  have : (∑ x : F, InvTeichmullerCharacter PP τ.toRingHom x) * (InvTeichmullerCharacter PP τ.toRingHom (-1) - 1)
      = 0 := by rw [mul_sub, mul_comm, h, mul_one, sub_self]
  exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hc)

end G
end PadicSections
