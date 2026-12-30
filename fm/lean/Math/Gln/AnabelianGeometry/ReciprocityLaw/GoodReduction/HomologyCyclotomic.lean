import Gln.AnabelianGeometry.ReciprocityLaw.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction.Homology
open NumberField

theorem eq_of_pow_eq_one_of_sub_mem {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {n : ℕ}
    (hn : (n : R) ∉ I) {a b : R} (ha : a ^ n = 1) (hb : b ^ n = 1) (h : a - b ∈ I) : a = b := by
  by_contra hab
  have hunit : IsUnit b := .of_pow_eq_one hb (by rintro rfl; simp at hn)
  have hsum := geom_sum₂_mul a b n
  rw [ha, hb, sub_self, mul_eq_zero_iff_right (sub_ne_zero.2 hab)] at hsum
  apply_fun Ideal.Quotient.mk I at hsum
  simp only [map_sum, map_mul, map_pow, map_zero, Ideal.Quotient.eq.2 h, geom_sum₂_self] at hsum
  apply hn
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ((hunit.map _).pow _).mul_left_eq_zero.1 hsum

variable {L : Type} [Field L] [NumberField L] {w : Place L} {ℓ q : ℕ} [Fact ℓ.Prime]
  {σ τ : GaloisGroup L}

theorem apply_eq_pow_of_pow_eq_one (hℓ : (ℓ : 𝓞 L) ∉ w.asIdeal)
    (hσ : ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure L)), 𝔓.IsPrime ∧ 𝔓.LiesOver w.asIdeal ∧
      ∀ x, σ • x - x ^ q ∈ 𝔓) {n : ℕ} {ζ : AlgebraicClosure L} (hζ : ζ ^ ℓ ^ n = 1) :
    σ ζ = ζ ^ q := by
  obtain ⟨𝔓, h𝔓, _, hσ⟩ := hσ
  obtain ⟨x, rfl⟩ : ∃ x : 𝓞 (AlgebraicClosure L), x.val = ζ :=
    ⟨⟨ζ, IsIntegral.of_pow (NeZero.pos (ℓ ^ n)) (hζ ▸ isIntegral_one)⟩, rfl⟩
  have hx : x ^ ℓ ^ n = 1 := RingOfIntegers.ext hζ
  have hn : ((ℓ ^ n : ℕ) : 𝓞 (AlgebraicClosure L)) ∉ 𝔓 := fun h => hℓ <| by
    rw [Ideal.mem_of_liesOver 𝔓 w.asIdeal, map_natCast]
    exact h𝔓.mem_of_pow_mem n (by simpa using h)
  exact congrArg RingOfIntegers.val (eq_of_pow_eq_one_of_sub_mem hn
    (by rw [← smul_pow', hx, smul_one]) (by rw [pow_right_comm, hx, one_pow]) (hσ x))

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {θ : AlgebraicClosure L →+* Ω} {s : Ω ≃+* Ω}

theorem cyclotomicCharacter_eq (hℓ : (ℓ : 𝓞 L) ∉ w.asIdeal) (hs : ∀ y, θ (τ y) = s (θ y))
    (hτ : IsConj τ σ) (hσ : ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure L)), 𝔓.IsPrime ∧
      𝔓.LiesOver w.asIdeal ∧ ∀ x, σ • x - x ^ q ∈ 𝔓) :
    (cyclotomicCharacter Ω ℓ s : ℤ_[ℓ]) = q := by
  have : CharZero Ω := charZero_of_injective_ringHom θ.injective
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure L) (ℓ ^ n)
  have hpow : τ ζ = ζ ^ q := by
    obtain ⟨c, rfl⟩ := isConj_iff.1 hτ.symm
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, apply_eq_pow_of_pow_eq_one (n := n) hℓ hσ
      (by rw [← map_pow, hζ.pow_eq_one, map_one])]
    simp
  have hθ := hζ.map_of_injective θ.injective
  have h := cyclotomicCharacter.spec ℓ s (θ ζ) hθ.pow_eq_one
  rw [← hs, hpow, map_pow, (hθ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq,
    ← hθ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at h
  rw [map_natCast, h]

theorem cyclotomicCharacter_eq_one (hℓ : (ℓ : 𝓞 L) ∉ w.asIdeal) (hs : ∀ y, θ (τ y) = s (θ y))
    (hτ : IsConj τ σ) (hσ : IsInertia w σ) : (cyclotomicCharacter Ω ℓ s : ℤ_[ℓ]) = 1 :=
  (cyclotomicCharacter_eq (q := 1) hℓ hs hτ (by simpa only [pow_one, IsInertia] using hσ)).trans
    Nat.cast_one

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction.Homology
