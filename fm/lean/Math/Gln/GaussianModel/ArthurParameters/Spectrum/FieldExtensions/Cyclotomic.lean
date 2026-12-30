import Gln.GaussianModel.ArthurParameters.Spectrum.FieldExtensions.GaloisPrimes

set_option backward.isDefEq.respectTransparency false
namespace ArthurParameters.GaloisExtensionPrimes
open NumberField IsDedekindDomain Module
open scoped Pointwise
variable {E M : Type} [Field E] [NumberField E] [Field M] [NumberField M] [Algebra E M] (v : HeightOneSpectrum (𝓞 E))
  (w : HeightOneSpectrum (𝓞 M)) {N l d : ℕ} {Q : Property}

theorem root_eq {R S : Type} [CommRing R] [IsDomain R] [CommRing S] (f : R →+* S) (ne : (l : S) ≠ 0) {x y : R} (hx : x ^ l = 1) (hy : y ^ l = 1)
    (e : f x = f y) : x = y := by
  have := geom_sum₂_mul x y l
  rw [hx, hy, sub_self, mul_eq_zero, sub_eq_zero] at this
  refine this.resolve_left fun h => ne ?_
  have u : IsUnit (f y) := (IsUnit.of_pow_eq_one hy (by rintro rfl; simp at ne)).map f
  have := congrArg f h
  simp only [map_sum, map_mul, map_pow, e, geom_sum₂_self, map_zero] at this
  exact (u.pow _).mul_left_eq_zero.1 this

section
variable [w.asIdeal.LiesOver v.asIdeal] [Fact l.Prime] (d0 : d ≠ 0) (one : (v.asIdeal.absNorm : ZMod l) ^ d = 1)
include d0 one

theorem cast_ne : (l : 𝓞 M ⧸ w.asIdeal) ≠ 0 := fun z => by
  have q : (v.asIdeal.absNorm : 𝓞 M ⧸ w.asIdeal) = 0 := by
    have := (Ideal.mem_of_liesOver w.asIdeal _ _).1 v.asIdeal.absNorm_mem
    simpa using Ideal.Quotient.eq_zero_iff_mem.2 this
  obtain ⟨c, h⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v.asIdeal.absNorm ^ d - 1) l).1 (by simp [one])
  simpa [q, z, d0] using congrArg (Int.cast : ℤ → 𝓞 M ⧸ w.asIdeal) h

variable [IsCyclotomicExtension {l} E M]

theorem norm_eq_one : (w.asIdeal.absNorm : ZMod l) = 1 := by
  have z := (IsCyclotomicExtension.zeta_spec l E M).toInteger_isPrimitiveRoot
  generalize (IsCyclotomicExtension.zeta_spec l E M).toInteger = ζ at z
  let _ := Ideal.Quotient.field w.asIdeal
  let _ := Fintype.ofFinite (𝓞 M ⧸ w.asIdeal)
  have : ζ ^ w.asIdeal.absNorm = ζ ^ 1 := root_eq (Ideal.Quotient.mk _) (cast_ne v w d0 one) (by rw [pow_right_comm, z.pow_eq_one, one_pow])
    (by simp [z.pow_eq_one]) (by rw [map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, FiniteField.pow_card, pow_one])
  rw [(z.isOfFinOrder (NeZero.ne l)).pow_eq_pow_iff_modEq, ← z.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at this
  simpa using this

theorem card_stabilizer_dvd : Nat.card (MulAction.stabilizer Gal(M/E) w.asIdeal) ∣ d := by
  have z := IsCyclotomicExtension.zeta_spec l E M
  have z' := z.toInteger_isPrimitiveRoot
  have := isCyclic_of_injective _ (z.autToPow_injective E)
  rw [← IsCyclic.exponent_eq_card]
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun σ => Subtype.ext (z.autToPow_injective E (Units.ext ?_))
  let _ := Ideal.Quotient.field w.asIdeal
  let _ := Ideal.Quotient.field v.asIdeal
  let _ := Fintype.ofFinite (𝓞 E ⧸ v.asIdeal)
  have : SMulCommClass Gal(M/E) (𝓞 E) (𝓞 M) := have := IsCyclotomicExtension.isGalois {l} E M; inferInstance
  obtain ⟨j, hj⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (𝓞 E ⧸ v.asIdeal) (𝓞 M ⧸ w.asIdeal)).2
    (Ideal.Quotient.stabilizerHom w.asIdeal v.asIdeal _ σ)
  have s : σ • z.toInteger = z.toInteger ^ (z.autToPow E σ : ZMod l).val := RingOfIntegers.ext (z.autToPow_spec E σ).symm
  have : z.toInteger ^ v.asIdeal.absNorm ^ j.1 = z.toInteger ^ (z.autToPow E σ : ZMod l).val := by
    refine root_eq (Ideal.Quotient.mk _) (cast_ne v w d0 one) ?_ ?_ ?_
    iterate 2 rw [pow_right_comm, z'.pow_eq_one, one_pow]
    rw [← s, map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    simpa [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] using congr($hj (Ideal.Quotient.mk _ z.toInteger))
  rw [(z'.isOfFinOrder (NeZero.ne l)).pow_eq_pow_iff_modEq, ← z'.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at this
  rw [Subgroup.coe_pow, map_pow, Units.val_pow_eq_pow_val, ← this, Nat.cast_pow, pow_right_comm, one]
  simp

end

theorem exists_prime {q : ℕ} (hq : 1 < q) (hd : d.Prime) (lt : q < d) : ∃ l : ℕ, l.Prime ∧ d < l ∧ (q : ZMod l) ^ d = 1 ∧ (q : ZMod l) ≠ 1 := by
  obtain ⟨l, hl, dvd⟩ := Nat.exists_prime_and_dvd (n := ∑ i ∈ Finset.range d, q ^ i) (by
    have := Finset.single_le_sum (f := (q ^ ·)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hd.one_lt)
    simp only [pow_one] at this
    omega)
  have := Fact.mk hl
  have := Fact.mk hd
  have s : ∑ i ∈ Finset.range d, (q : ZMod l) ^ i = 0 := by simpa using (ZMod.natCast_eq_zero_iff _ _).2 dvd
  have one : (q : ZMod l) ^ d = 1 := by rw [← sub_eq_zero, ← geom_sum_mul, s, zero_mul]
  have ne : (q : ZMod l) ≠ 1 := fun e => by
    obtain rfl : l = d := (Nat.prime_dvd_prime_iff_eq hl hd).1 (by simpa [e, ZMod.natCast_eq_zero_iff] using s)
    have := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt lt, ZMod.val_one] at this
    omega
  have o := ZMod.orderOf_dvd_card_sub_one (a := (q : ZMod l)) fun e => by simp [e, hd.ne_zero] at one
  rw [orderOf_eq_prime one ne] at o
  have := hl.two_le
  have := Nat.le_of_dvd (by omega) o
  exact ⟨l, hl, by omega, one, ne⟩

end ArthurParameters.GaloisExtensionPrimes
