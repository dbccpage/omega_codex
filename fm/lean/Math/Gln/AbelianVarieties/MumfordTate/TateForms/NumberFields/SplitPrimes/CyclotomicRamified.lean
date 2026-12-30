import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.SplitPrimes.CyclotomicUnramified

open Polynomial
open scoped NumberField

namespace MumfordTateTateForms

theorem complex_ringAut_mul_apply (a b : ℂ ≃+* ℂ) (z : ℂ) : (a * b) z = a (b z) := rfl

theorem ringAut_pow_factorial_finrank_apply_eq (σ : ℂ ≃+* ℂ) (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] :
    ∀ z ∈ F, (σ ^ (Module.finrank ℚ F).factorial) z = z := by
  set D := Module.finrank ℚ F with hD
  let φ : Fin (D + 1) → (F →ₐ[ℚ] ℂ) := fun j =>
    ((σ ^ (j : ℕ)).toRingHom.comp (algebraMap F ℂ)).toRatAlgHom
  have hcard : Fintype.card (F →ₐ[ℚ] ℂ) < Fintype.card (Fin (D + 1)) := by
    rw [AlgHom.card, Fintype.card_fin]
    exact Nat.lt_succ_self D
  obtain ⟨i, j, hij, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  have key : ∀ a b : Fin (D + 1), a < b → φ a = φ b →
      ∀ z ∈ F, (σ ^ ((b : ℕ) - a)) z = z := by
    intro a b hab he z hz
    have h1 : (σ ^ (a : ℕ)) z = (σ ^ (b : ℕ)) z := by
      have := congrArg (fun f => f ⟨z, hz⟩) he
      simpa [φ] using this
    have h2 : σ ^ (b : ℕ) = σ ^ (a : ℕ) * σ ^ ((b : ℕ) - a) := by
      rw [← pow_add]
      congr 1
      have : (a : ℕ) < b := hab
      omega
    rw [h2, complex_ringAut_mul_apply] at h1
    exact ((σ ^ (a : ℕ)).injective h1).symm
  obtain ⟨s, hs0, hsD, hfix⟩ : ∃ s : ℕ, 0 < s ∧ s ≤ D ∧ ∀ z ∈ F, (σ ^ s) z = z := by
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨(j : ℕ) - i, ?_, ?_, key i j h hφ⟩
      · have : (i : ℕ) < j := h
        omega
      · have := j.2
        omega
    · refine ⟨(i : ℕ) - j, ?_, ?_, key j i h hφ.symm⟩
      · have : (j : ℕ) < i := h
        omega
      · have := i.2
        omega
  obtain ⟨t, ht⟩ := Nat.dvd_factorial hs0 hsD
  intro z hz
  rw [ht, pow_mul]
  clear ht
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ, complex_ringAut_mul_apply, hfix z hz, ih]

theorem ringHom_map_int_aeval {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (x : A)
    (P : ℤ[X]) : f (aeval x P) = aeval (f x) P :=
  (Polynomial.aeval_algHom_apply f.toIntAlgHom x P).symm

theorem intermediateField_coe_int_aeval {K : IntermediateField ℚ ℂ} (x : K) (P : ℤ[X]) :
    ((aeval x P : K) : ℂ) = aeval (x : ℂ) P :=
  ringHom_map_int_aeval K.val.toRingHom x P

theorem padicAlgCl_norm_aeval_sub_le {p : ℕ} [Fact p.Prime] {a b : PadicAlgCl p} (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) (P : ℤ[X]) : ‖aeval b P - aeval a P‖ ≤ ‖b - a‖ := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, map_add, add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP hQ)
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, ← mul_sub, ← geom_sum₂_mul, ← mul_assoc, norm_mul,
      norm_mul]
    have h1 : ‖(algebraMap ℤ (PadicAlgCl p)) c‖ ≤ 1 := by
      rw [eq_intCast]
      exact padicAlgCl_norm_intCast_le_one₂ c
    have h2 : ‖∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i)‖ ≤ 1 := by
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      intro i _
      rw [norm_mul, norm_pow, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hb) (by positivity)
        (pow_le_one₀ (norm_nonneg _) ha)
    calc ‖(algebraMap ℤ (PadicAlgCl p)) c‖ * ‖∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i)‖ *
          ‖b - a‖ ≤ 1 * 1 * ‖b - a‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          rw [one_mul]
          exact mul_le_one₀ h1 (norm_nonneg _) h2
      _ = ‖b - a‖ := by ring

theorem exists_inert_cyclotomicCharacter_pow_ne_one {p : ℕ} [Fact p.Prime] (ι : Qb →+* PadicAlgCl p)
    (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] {d : ℕ} (hd : d ≠ 0) :
    ∃ σ : ℂ ≃+* ℂ, Inert ι σ ∧ (∀ z ∈ F, σ z = z) ∧ cyclotomicCharacter ℂ p σ ^ d ≠ 1 := by
  have hp : p.Prime := Fact.out
  set D := Module.finrank ℚ F with hD
  set k := D.factorial * d with hk
  set ν := (1 + p) ^ k with hν
  have hνlt : (1 + p) ^ k < p ^ ν := Nat.lt_pow_self hp.one_lt
  haveI : NeZero (p ^ ν) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let L : IntermediateField ℚ ℂ :=
    IntermediateField.adjoin ℚ {b : ℂ | ∃ n ∈ ({p ^ ν} : Set ℕ), n ≠ 0 ∧ b ^ n = 1}
  haveI hcyc : IsCyclotomicExtension {p ^ ν} ℚ L := by
    apply IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
    intro n hn hn0
    rw [Set.mem_singleton_iff] at hn
    subst hn
    exact ⟨_, Complex.isPrimitiveRoot_exp _ hn0⟩
  haveI : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p ^ ν} ℚ L
  haveI : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  set ζL := IsCyclotomicExtension.zeta (p ^ ν) ℚ L with hζLdef
  have hζL : IsPrimitiveRoot ζL (p ^ ν) := IsCyclotomicExtension.zeta_spec (p ^ ν) ℚ L
  have hcop : (1 + p).Coprime (p ^ ν) := by
    apply Nat.Coprime.pow_right
    simp
  have hμ : IsPrimitiveRoot (ζL ^ (1 + p)) (p ^ ν) := hζL.pow_of_coprime _ hcop
  have hirr : Irreducible (cyclotomic (p ^ ν) ℚ) :=
    cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero))
  set τ := IsCyclotomicExtension.fromZetaAut hμ hirr with hτdef
  have hτ : τ ζL = ζL ^ (1 + p) := IsCyclotomicExtension.fromZetaAut_spec hμ hirr
  have hIC := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime_pow hζL
  set ζ : ℂ := (ζL : ℂ) with hζdef
  have hζ : IsPrimitiveRoot ζ (p ^ ν) := hζL.map_of_injective (f := L.val) Subtype.val_injective
  have hζint : IsIntegral ℚ ζ :=
    (hζ.isIntegral (Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero))).tower_top
  let ζQ : Qb := ⟨ζ, hζint⟩
  have hζQN : ζQ ^ (p ^ ν) = 1 := by
    apply Subtype.ext
    simp only [IntermediateField.coe_pow, IntermediateField.coe_one, ζQ]
    exact hζ.pow_eq_one
  set a := ι ζQ with ha
  have haN : a ^ (p ^ ν) = 1 := by rw [ha, ← map_pow, hζQN, map_one]
  have hna : ‖a‖ = 1 := padicAlgCl_norm_eq_one_of_pow_eq_one (pow_ne_zero _ hp.ne_zero) haN
  have hap : (a ^ p) ^ (p ^ ν) = 1 := by rw [← pow_mul, mul_comm, pow_mul, haN, one_pow]
  have hclose : ‖a ^ (1 + p) - a‖ < 1 := by
    have h1 : a ^ (1 + p) - a = a * (a ^ p - 1) := by ring
    rw [h1, norm_mul, hna, one_mul]
    exact norm_sub_one_lt_one_of_pow_prime_pow_eq_one₈ hap
  have hnb : ‖a ^ (1 + p)‖ ≤ 1 := by rw [norm_pow, hna, one_pow]
  have hlift : ∀ (x : 𝓞 L) (y y' : Qb), (y : ℂ) = (x : L) → (y' : ℂ) = τ.toRingEquiv x →
      ‖ι y' - ι y‖ < 1 := by
    intro x y y' hy hy'
    obtain ⟨w, hw⟩ := hIC.isIntegral_iff.mp (NumberField.RingOfIntegers.isIntegral_coe x)
    have hwmem : (w : L) ∈ (aeval ζL : ℤ[X] →ₐ[ℤ] L).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact w.2
    obtain ⟨P, hP⟩ := hwmem
    have hxL : ((x : L)) = aeval ζL P := by
      have e1 : (x : L) = algebraMap (𝓞 L) L x := rfl
      rw [e1, ← hw]
      exact hP.symm
    have hτx : τ.toRingEquiv (x : L) = aeval (ζL ^ (1 + p)) P := by
      rw [hxL, ← hτ]
      exact ringHom_map_int_aeval τ.toRingEquiv.toRingHom ζL P
    have hyv : y = aeval ζQ P := by
      apply Subtype.ext
      rw [hy, hxL, intermediateField_coe_int_aeval, intermediateField_coe_int_aeval]
    have hyv' : y' = aeval (ζQ ^ (1 + p)) P := by
      apply Subtype.ext
      rw [hy', hτx, intermediateField_coe_int_aeval, intermediateField_coe_int_aeval]
      simp [ζQ, ζ]
    rw [hyv, hyv', ringHom_map_int_aeval ι, ringHom_map_int_aeval ι, map_pow]
    exact lt_of_le_of_lt (padicAlgCl_norm_aeval_sub_le hna.le hnb P) hclose
  obtain ⟨σ0, hσ0, hσ0L⟩ := exists_inert_lift ι τ.toRingEquiv hlift
  have hσ0ζ : σ0 ζ = ζ ^ (1 + p) := by
    have := hσ0L ζL
    rw [this]
    simp [hτ, ζ]
  refine ⟨σ0 ^ D.factorial, hσ0.pow _, ringAut_pow_factorial_finrank_apply_eq σ0 F, ?_⟩
  intro hone
  set c := PadicInt.toZModPow ν (cyclotomicCharacter ℂ p σ0 : ℤ_[p]) with hc
  have hs := cyclotomicCharacter.spec p (n := ν) σ0 ζ hζ.pow_eq_one
  rw [hσ0ζ] at hs
  have hmod : c.val ≡ 1 + p [MOD p ^ ν] := by
    have h3 := (IsOfFinOrder.pow_eq_pow_iff_modEq (hζ.isOfFinOrder (pow_ne_zero _ hp.ne_zero))).mp hs.symm
    rw [← hζ.eq_orderOf] at h3
    exact h3
  have hcz : c = ((1 + p : ℕ) : ZMod (p ^ ν)) := by
    rw [← ZMod.natCast_zmod_val c, ZMod.natCast_eq_natCast_iff]
    exact hmod
  have h4 : (cyclotomicCharacter ℂ p σ0 : ℤ_[p]) ^ k = 1 := by
    have := congrArg (fun u : ℤ_[p]ˣ => (u : ℤ_[p])) hone
    simpa [map_pow, ← pow_mul, hk] using this
  have h5 := congrArg (PadicInt.toZModPow ν) h4
  rw [map_pow, map_one, ← hc, hcz, ← Nat.cast_pow] at h5
  have h5' : (1 + p) ^ k ≡ 1 [MOD p ^ ν] := by
    rw [← ZMod.natCast_eq_natCast_iff, h5, Nat.cast_one]
  have h6 : (1 + p) ^ k % p ^ ν = 1 % p ^ ν := h5'
  rw [Nat.mod_eq_of_lt hνlt, Nat.mod_eq_of_lt (Nat.one_lt_pow (show ν ≠ 0 from pow_ne_zero _ (by omega)) hp.one_lt)] at h6
  have hk0 : k ≠ 0 := by
    rw [hk]
    exact mul_ne_zero (Nat.factorial_ne_zero _) hd
  have h7 : 1 < (1 + p) ^ k := Nat.one_lt_pow hk0 (by have := hp.one_lt; omega)
  omega

end MumfordTateTateForms
