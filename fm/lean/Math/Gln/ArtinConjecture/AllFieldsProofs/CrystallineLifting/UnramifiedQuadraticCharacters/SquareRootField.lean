import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.UnramifiedQuadraticCharacters.CyclotomicField

noncomputable section
namespace ArtinAllFieldsProofs.LubinTateCrystallineCharacter
open PadicHodge ArtinAllFieldsProofs.CrystallinePath

variable {p : ℕ} [hp : Fact p.Prime]

theorem k0_eq (C : ArtinAllFields.EF.Const p) : K0 p = UnramifiedQuadraticBase C := by
  set B := C.B
  set r : Qp p := B.j B.root with hr
  have r2 : r ^ 2 = -(B.d₀ : Qp p) := by rw [hr, ← map_pow, B.root_sq, map_neg, map_natCast]
  have p7 := B.seven_le
  have d0 : (B.d₀ : ZMod p) ≠ 0 := fun h => B.inert (by rw [h, neg_zero]; exact ⟨0, (mul_zero 0).symm⟩)
  have dn : ‖(B.d₀ : Qp p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Qp p)), PadicAlgCl.norm_extends, Padic.norm_natCast_eq_one_iff,
      Nat.Prime.coprime_iff_not_dvd hp.out]
    exact fun h => d0 ((ZMod.natCast_eq_zero_iff _ _).2 h)
  have rn : ‖r‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [← norm_pow, r2, norm_neg, dn])
  have hz : (-(B.d₀ : ZMod p)) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one (neg_ne_zero.2 d0)
  have near : ‖r ^ (p ^ 2 - 1) - 1‖ < 1 := by
    obtain ⟨m, hm⟩ : 2 ∣ p + 1 := by
      rcases hp.out.eq_two_or_odd with h | h <;> omega
    have e : r ^ (p ^ 2 - 1) - 1 = algebraMap ℚ_[p] (Qp p) (((-(B.d₀ : ℤ_[p])) ^ (p - 1)) ^ m - 1 : ℤ_[p]) := by
      rw [n_eq, hm, mul_assoc, pow_mul, r2, mul_comm m, pow_mul]; simp
    rw [e, PadicAlgCl.norm_extends]
    refine PadicInt.mem_nonunits.1 (show _ ∈ IsLocalRing.maximalIdeal ℤ_[p] from ?_)
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, map_pow, map_pow, map_neg, map_natCast, hz,
      one_pow, sub_self]
  obtain ⟨η, hη, he⟩ := near_root n_pos isPrimitiveRoot_zeta₂ near
  have ηK : η ∈ K0 p := IntermediateField.subset_adjoin _ _ hη
  have rK : r ∈ K0 p := mem_K0 fun g hg => by
    have e2 : g r ^ 2 = r ^ 2 := by rw [← map_pow, r2, map_neg, map_natCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with h | h
    · exact h
    exfalso
    have l : ‖g r - r‖ < 1 := by
      refine norm_sub_lt_one_trans₄ (b := η) ?_ (by rwa [norm_sub_rev])
      rw [← fix_K0 hg ηK, ← map_sub, gal_norm]; exact he
    rw [h, show -r - r = -((2 : ℕ) * r) by push_cast; ring, norm_neg, norm_mul, rn, mul_one,
      ← map_natCast (algebraMap ℚ_[p] (Qp p)), PadicAlgCl.norm_extends, Padic.norm_natCast_lt_one_iff] at l
    have := Nat.le_of_dvd two_pos l
    omega
  show K0 p = IntermediateField.adjoin ℚ_[p] {r}
  refine le_antisymm ?_ (IntermediateField.adjoin_simple_le_iff.2 rK)
  obtain ⟨a, b, e⟩ := K0_repr rK
  have b0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, add_zero] at e
    have a1 : ‖a‖ ≤ 1 := by rw [← PadicAlgCl.norm_extends, ← e, rn]
    let z : ℤ_[p] := ⟨a, a1⟩
    refine B.inert ⟨PadicInt.toZMod z, ?_⟩
    have : z ^ 2 = -(B.d₀ : ℤ_[p]) := by
      refine PadicInt.ext ((algebraMap ℚ_[p] (Qp p)).injective ?_)
      simp only [PadicInt.coe_pow, PadicInt.coe_neg, PadicInt.coe_natCast, map_pow, map_neg, map_natCast]
      rw [show algebraMap ℚ_[p] (Qp p) (z : ℚ_[p]) = r from e.symm, r2]
    rw [← sq, ← map_pow, this, map_neg, map_natCast]
  rw [K0_eq, IntermediateField.adjoin_simple_le_iff]
  have hrm := IntermediateField.mem_adjoin_simple_self ℚ_[p] r
  have : zt p = (r - algebraMap _ _ a) * (algebraMap ℚ_[p] (Qp p) b)⁻¹ := by
    have : algebraMap ℚ_[p] (Qp p) b ≠ 0 := (map_ne_zero _).2 b0
    rw [e]; field_simp; ring
  rw [this]
  exact mul_mem (sub_mem hrm (IntermediateField.algebraMap_mem _ a)) (inv_mem (IntermediateField.algebraMap_mem _ b))

end ArtinAllFieldsProofs.LubinTateCrystallineCharacter
