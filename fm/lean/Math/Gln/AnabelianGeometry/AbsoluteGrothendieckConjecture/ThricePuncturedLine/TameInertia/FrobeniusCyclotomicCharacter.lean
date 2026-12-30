import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.TameInertia.ValuationDecompositionGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.QuotientExtension

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Chi)
open AbsoluteGrothendieck.GenusZeroProLGluing (chi)
open IsLocalRing

section
variable {k : Type} [Field k] [CharZero k] {O : ValuationSubring (Kb k)}

theorem rootOfUnity_eq_of_valuation_sub_lt_one₃ {N : ℕ} (hN : O.valuation (N : Kb k) = 1) {x y : Kb k} (hx : x ^ N = 1) (hy : y ^ N = 1)
    (h : O.valuation (x - y) < 1) : x = y := by
  have h0 : N ≠ 0 := by
    rintro rfl
    simp at hN
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp [h0] at hy
  have hv : ∀ z : Kb k, z ^ N = 1 → O.valuation z = 1 := fun z hz =>
    (pow_eq_one_iff_of_nonneg zero_le h0).1 (by rw [← map_pow, hz, map_one])
  have hw : (x / y) ^ N = 1 := by rw [div_pow, hx, hy, div_one]
  have h1 : O.valuation (x / y - 1) < 1 := by
    rw [div_sub_one hy0, map_div₀, hv y hy, div_one]
    exact h
  by_contra hn
  have h2 : x / y ≠ 1 := fun e => hn (by rwa [div_eq_one_iff_eq hy0] at e)
  refine sum_range_ne_zero_of_valuation_sub_lt hN one_ne_zero (fun i => (x / y) ^ i) (fun i => ?_) ?_
  · rw [map_one]
    induction i with
    | zero => simp
    | succ i ih =>
      have e : (x / y) ^ (i + 1) - 1 = (x / y) * ((x / y) ^ i - 1) + (x / y - 1) := by ring
      rw [e]
      refine Valuation.map_add_lt _ ?_ h1
      rwa [map_mul, hv _ hw, one_mul]
  · rw [geom_sum_eq h2, hw, sub_self, zero_div]

theorem cyclotomicChar_eq_of_frobenius_congr {l : ℕ} [Fact l.Prime] {q : ℕ} (hq : q.Prime) (hl : q ≠ l) (hO : (q : Kb k) ∈ O.nonunits) {σ : AbsGaloisGroup₂ k}
    {a : ℕ} (h : ∀ z ∈ O, O.valuation (σ z - z ^ a) < 1) : (chi l k σ : ℤ_[l]) = a := by
  refine PadicInt.ext_of_toZModPow.1 fun j => ?_
  have hN : O.valuation ((l ^ j : ℕ) : Kb k) = 1 :=
    cop_nat (((Nat.coprime_primes hq Fact.out).2 hl).pow_right j) hO
  have h0 : l ^ j ≠ 0 := pow_ne_zero j (Fact.out : l.Prime).ne_zero
  have hc : Chi σ (l ^ j) a := fun z hz => by
    refine rootOfUnity_eq_of_valuation_sub_lt_one₃ hN (by rw [← map_pow, hz, map_one]) (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]) (h z ?_)
    rw [← O.valuation_le_one_iff]
    exact ((pow_eq_one_iff_of_nonneg zero_le h0).1 (by rw [← map_pow, hz, map_one])).le
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.GenusZeroProLGluing.co_chi l hc
  rw [ht, map_add, nsmul_eq_mul, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]

theorem frobenius_residueField_bijective {q : ℕ} [Fact q.Prime] [CharP (ResidueField O) q] :
    Function.Bijective (frobenius (ResidueField O) q) := by
  refine ⟨RingHom.injective _, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := residue_surjective x
  have h0 := (Fact.out : q.Prime).pos
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : Kb k) h0
  have h1 : w ∈ O := by
    rw [← O.valuation_le_one_iff, ← pow_le_one_iff_of_nonneg zero_le h0.ne', ← map_pow, hw]
    exact O.valuation_le_one z
  refine ⟨residue O ⟨w, h1⟩, ?_⟩
  rw [frobenius_def, ← map_pow]
  congr 1
  exact Subtype.ext hw
end

theorem exists_frobenius_mem_decomposition (hR : Res_Cut) {q : ℕ} (hq : q.Prime) (O : ValuationSubring (Kb ℚ)) (hO : (q : Kb ℚ) ∈ O.nonunits) :
    ∃ φ ∈ Dec O, ∀ z ∈ O, O.valuation (φ z - z ^ q) < 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : CharP (ResidueField O) q := by
    rw [CharP.charP_iff_prime_eq_zero hq, ← map_natCast (residue O), residue_eq_zero_iff, O.valuation_lt_one_iff]
    exact hO
  obtain ⟨φ, hφ, -, h⟩ := hR ⊥ O (RingEquiv.ofBijective _ (frobenius_residueField_bijective (q := q))) (by
    intro z hz
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 hz
    have h1 : z * ((r.den : ℤ) : O) = (r.num : O) := by
      apply Subtype.ext
      push_cast
      rw [← hr, eq_ratCast]
      exact_mod_cast congrArg (Rat.cast : ℚ → Kb ℚ) (Rat.mul_den_eq_num r)
    have h2 := congrArg (residue O) h1
    rw [map_mul, map_intCast, map_intCast] at h2
    have h3 : ((r.den : ℤ) : ResidueField O) ≠ 0 := fun e => by
      rw [e, mul_zero] at h2
      have h4 := (Rat.isCoprime_num_den r).map (Int.castRingHom (ResidueField O))
      rw [eq_intCast, eq_intCast, e, ← h2] at h4
      exact not_isCoprime_zero_zero h4
    have h5 := congrArg (frobenius (ResidueField O) q) h2
    rw [map_mul, map_intCast, map_intCast, ← h2] at h5
    exact mul_right_cancel₀ h3 h5)
  refine ⟨φ, hφ, fun z hz => ?_⟩
  have h1 := h ⟨z, hz⟩ ⟨φ z, (hφ z).1 hz⟩ rfl
  rw [RingEquiv.ofBijective_apply, frobenius_def, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
    O.valuation_lt_one_iff] at h1
  exact h1

end AbsoluteGrothendieck.ThricePuncturedLine
