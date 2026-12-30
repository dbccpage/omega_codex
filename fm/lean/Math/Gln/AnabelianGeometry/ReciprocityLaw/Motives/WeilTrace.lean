import Gln.AnabelianGeometry.ReciprocityLaw.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
open NumberField Matrix Polynomial

theorem charpoly_coeff_one_eq {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (A : GL n R) :
    A.val.charpoly.coeff 1 = -(A.val.charpoly.coeff 0 * A⁻¹.val.trace) := by
  obtain ⟨c, hc⟩ : ∃ c, A.val.charpoly = C c * A⁻¹.val.charpolyRev := by
    refine ⟨(-1) ^ Fintype.card n * Ring.inverse A⁻¹.val.det, ?_⟩
    rw [C_mul, C_pow, C_neg, C_1, ← charpoly_inv _ A⁻¹.isUnit, ← coe_units_inv, inv_inv]
  rw [hc, coeff_C_mul, coeff_C_mul, coeff_charpolyRev_eq_neg_trace, coeff_zero_eq_eval_zero,
    eval_charpolyRev, mul_one, mul_neg]

theorem coeff_one_of_weil {q : ℕ} (hq : q ≠ 0) {P : ℤ[X]} (hP : IsWeilPolynomial q P) :
    P.coeff 0 ≠ 0 ∧ P.coeff 1 * q = P.coeff 0 * P.nextCoeff := by
  have hs := IsAlgClosed.splits (P.map (algebraMap ℤ ℂ))
  have h0 : (P.map (algebraMap ℤ ℂ)).eval 0 ≠ 0 := fun h => by
    simpa [hq] using (hP.2 0 ((mem_roots (hP.1.map _).ne_zero).2 h)).symm
  have hinv : ∀ z ∈ P.aroots ℂ, 1 / (0 - z) * q = -starRingEnd ℂ z := fun z hz => by
    simp [Complex.inv_def z, Complex.normSq_eq_norm_sq, hP.2 z hz, hq]
  have hd := congrArg (· * (q : ℂ)) (hs.eval_derivative_eq_eval_mul_sum h0)
  rw [mul_assoc, ← Multiset.sum_map_mul_right, Multiset.map_congr rfl hinv, Multiset.sum_map_neg,
    ← map_multiset_sum, ← map_neg, ← hs.nextCoeff_eq_neg_sum_roots_of_monic (hP.1.map _),
    nextCoeff_map (RingHom.injective_int _)] at hd
  simp only [← coeff_zero_eq_eval_zero, coeff_derivative] at h0 hd
  exact ⟨by simpa using h0, Int.cast_injective (α := ℂ) (by simpa using hd)⟩

variable {K : Type} [Field K] [NumberField K]

theorem trace_inv_of_weil {ℓ N : ℕ} [Fact ℓ.Prime] (ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ])
    {v : Place K} {P : ℤ[X]} (hP : IsWeilPolynomial v.asIdeal.absNorm P)
    (h : FrobeniusPolynomial ρ v P) {σ : GaloisGroup K} (hσ : IsFrobenius v σ) :
    ∃ t : ℚ, (ρ σ).val.trace = t ∧ (ρ σ⁻¹).val.trace = t / (v.asIdeal.absNorm : ℚ_[ℓ]) := by
  have hq : v.asIdeal.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot
  obtain ⟨h0, h1⟩ := coeff_one_of_weil hq hP
  refine ⟨-P.nextCoeff, ?_, ?_⟩
  · rw [trace_eq_neg_charpoly_nextCoeff, h σ hσ, nextCoeff_map (RingHom.injective_int _)]
    simp
  · have hA := charpoly_coeff_one_eq (ρ σ)
    simp only [h σ hσ, coeff_map, eq_intCast] at hA
    rw [map_inv, eq_div_iff (Nat.cast_ne_zero.2 hq), Rat.cast_neg, Rat.cast_intCast]
    refine mul_left_cancel₀ (Int.cast_ne_zero.2 h0) ?_
    apply_fun (Int.cast : ℤ → ℚ_[ℓ]) at h1
    push_cast at h1
    linear_combination v.asIdeal.absNorm * hA - h1

theorem frobenius_apply_of_pow_eq_one {v : Place K} {σ : GaloisGroup K} (hσ : IsFrobenius v σ)
    {m : ℕ} (hm : (m : 𝓞 K) ∉ v.asIdeal) {ζ : AlgebraicClosure K} (hζ : ζ ^ m = 1) :
    σ ζ = ζ ^ v.asIdeal.absNorm := by
  obtain ⟨𝔓, -, h𝔓, h⟩ := hσ
  have hq : Nat.card (𝓞 K ⧸ 𝔓.under (𝓞 K)) = v.asIdeal.absNorm := by rw [← h𝔓.over]; rfl
  have hF : (RingOfIntegers.mapAlgHom σ).IsArithFrobAt 𝔓 := fun x => hq ▸ h x
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  let z : 𝓞 (AlgebraicClosure K) := ⟨ζ, .of_pow hm0.bot_lt (hζ ▸ isIntegral_one)⟩
  have hz := hF.apply_of_pow_eq_one (ζ := z) (m := m) (RingOfIntegers.ext hζ)
    (by rwa [Ideal.mem_of_liesOver 𝔓, map_natCast] at hm)
  rw [hq] at hz
  exact congrArg RingOfIntegers.val hz

theorem cyclotomicCharacter_frobenius {k : Type} [Field k] (τ : AlgebraicClosure K ≃+* k) {ℓ : ℕ}
    [Fact ℓ.Prime] {v : Place K} (hv : (ℓ : 𝓞 K) ∉ v.asIdeal) {σ : GaloisGroup K}
    (hσ : IsFrobenius v σ) :
    (cyclotomicCharacter k ℓ (τ.symm.trans (σ.toRingEquiv.trans τ)) : ℤ_[ℓ]) =
      v.asIdeal.absNorm := by
  have : IsAlgClosed k := .of_ringEquiv _ _ τ
  have : CharZero k := τ.symm.toRingHom.charZero
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  rw [cyclotomicCharacter.toZModPow, map_natCast]
  refine (modularCyclotomicCharacter.unique _ _ _ fun t ht => ?_).symm
  rw [mem_rootsOfUnity'] at ht
  have h := frobenius_apply_of_pow_eq_one hσ (m := ℓ ^ n) (ζ := τ.symm t)
    (fun h => hv (v.isPrime.mem_of_pow_mem n (by simpa using h))) (by rw [← map_pow, ht, map_one])
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ ht]
  simp [h]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
