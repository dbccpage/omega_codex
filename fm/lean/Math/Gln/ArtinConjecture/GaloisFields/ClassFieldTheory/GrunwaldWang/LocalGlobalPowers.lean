import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.PowerResidue
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.SUnitsModPowers
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.NonPowerModPrimes
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GrunwaldWangTheorem
variable {F : Type} [Field F] [NumberField F]

theorem exists_char (v : HeightOneSpectrum (𝓞 F)) : ∃ l : ℕ, l.Prime ∧ (l : 𝓞 F) ∈ v.asIdeal := by
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  have : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  obtain ⟨l, hl⟩ := CharP.exists (𝓞 F ⧸ v.asIdeal)
  refine ⟨l, CharP.char_is_prime (𝓞 F ⧸ v.asIdeal) l, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact CharP.cast_eq_zero _ l

theorem localPower_of_mul_pow {p : ℕ} {v : HeightOneSpectrum (𝓞 F)} {x c : F} (hc : c ≠ 0) (h : IsLocalPowerTimesPrincipalUnit p v (x * c ^ p)) :
    IsLocalPowerTimesPrincipalUnit p v x := by
  obtain ⟨w, u, hu, e⟩ := h
  have hc' : algebraMap F (v.adicCompletion F) c ≠ 0 := by simpa using hc
  refine ⟨w / algebraMap F (v.adicCompletion F) c, u, hu, ?_⟩
  rw [map_mul, map_pow] at e
  rw [div_pow, div_mul_eq_mul_div, ← e, mul_div_assoc, div_self (pow_ne_zero _ hc'), mul_one]

theorem bad {p : ℕ} (hp : p.Prime) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : Fˣ)
    (hr : ¬ ∃ g : Fˣ, r = g ^ p) : ∃ v ∉ S, ¬ IsLocalPowerTimesPrincipalUnit p v (r : F) := by
  obtain ⟨⟨b, hb⟩, hbr⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors (𝓞 F)) (r : F)
  have b0 : (b : F) ≠ 0 := by
    simpa using nonZeroDivisors.ne_zero hb
  obtain ⟨c, hc⟩ := hbr
  let f : 𝓞 F := c * b ^ (p - 1)
  have hf : (f : F) = r * (b : F) ^ p := by
    have e : ((c : 𝓞 F) : F) = (b : F) * r := hc
    show ((c * b ^ (p - 1) : 𝓞 F) : F) = _
    rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow, ← RingOfIntegers.coe_eq_algebraMap,
      ← RingOfIntegers.coe_eq_algebraMap, e, mul_comm (b : F), mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hp.one_lt.le]
  have f0 : f ≠ 0 := fun e => by
    have := congrArg (fun x : 𝓞 F => (x : F)) e
    simp only [hf] at this
    rw [RingOfIntegers.coe_eq_algebraMap (0 : 𝓞 F), map_zero] at this
    exact (mul_ne_zero r.ne_zero (pow_ne_zero _ b0)) this
  have fnp : ∀ y : F, y ^ p ≠ (f : F) := fun y hy => hr ⟨Units.mk0 (y / b) (by
      rintro h
      rw [div_eq_zero_iff] at h
      rcases h with h | h
      · rw [h, zero_pow hp.ne_zero, hf] at hy
        exact (mul_ne_zero r.ne_zero (pow_ne_zero _ b0)) hy.symm
      · exact b0 h), Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, div_pow, hy, hf, mul_div_assoc, div_self (pow_ne_zero _ b0),
        mul_one])⟩
  choose l hl using fun v : HeightOneSpectrum (𝓞 F) => exists_char v
  obtain ⟨v, hvB, hfv, hroot⟩ := localGlobalPower hp f f0 fnp (S.image l) (by
    intro q hq
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hq
    exact (hl w).1)
  refine ⟨v, fun hv => hvB (l v) (Finset.mem_image_of_mem l hv) (hl v).2, fun h => ?_⟩
  obtain ⟨r0, hr0⟩ := resid p hp.pos v f hfv (by
    rw [hf]
    obtain ⟨w, u, hu, e⟩ := h
    refine ⟨w * algebraMap F (v.adicCompletion F) (b : F), u, hu, ?_⟩
    rw [map_mul, e, map_pow, mul_pow]; ring)
  exact hroot r0 hr0

theorem exists_finset_pow_of_local_pow (p : ℕ) (hp : p.Prime) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ T, v ∉ S) ∧
      ∀ f : Fˣ, (∀ v ∉ S, HasPowerValuation p v (f : F)) → (∀ v ∈ T, IsLocalPowerTimesPrincipalUnit p v (f : F)) → ∃ g : Fˣ, f = g ^ p := by
  obtain ⟨S₁, hS₁, -, hsel⟩ := sel p hp.pos S
  obtain ⟨R, hR⟩ := reps p hp.pos S₁ hS₁
  let T : Finset (HeightOneSpectrum (𝓞 F)) :=
    R.biUnion fun r => if h : ¬ ∃ g : Fˣ, r = g ^ p then {(bad hp S r h).choose} else ∅
  refine ⟨T, fun v hv => ?_, fun f hEV hLP => ?_⟩
  · obtain ⟨r, -, hr⟩ := Finset.mem_biUnion.1 hv
    by_cases h : ¬ ∃ g : Fˣ, r = g ^ p
    · rw [dif_pos h] at hr; obtain rfl := Finset.mem_singleton.1 hr; exact (bad hp S r h).choose_spec.1
    · rw [dif_neg h] at hr; exact absurd hr (Finset.notMem_empty _)
  obtain ⟨u, hu, g, rfl⟩ := hsel f hEV
  obtain ⟨r, hrR, g', rfl⟩ := hR u hu
  by_cases h : ∃ g₀ : Fˣ, r = g₀ ^ p
  · obtain ⟨g₀, rfl⟩ := h
    exact ⟨g₀ * g' * g, by rw [mul_pow, mul_pow]⟩
  · exfalso
    have hv : (bad hp S r h).choose ∈ T :=
      Finset.mem_biUnion.2 ⟨r, hrR, by rw [dif_pos h]; exact Finset.mem_singleton_self _⟩
    refine (bad hp S r h).choose_spec.2 (localPower_of_mul_pow (c := ((g' * g : Fˣ) : F)) (Units.ne_zero _) ?_)
    have := hLP _ hv
    convert this using 2
    push_cast; ring

end ArtinGaloisProofs.GrunwaldWangTheorem
