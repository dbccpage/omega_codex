import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.ScalarCommutators.Statement

namespace AbsoluteGrothendieck.GaussFields.ScalarCommutators

theorem pow_eq_pow_mod_of_pow_eq_one₅ {C : Type*} [Monoid C] {ω : C} {q : ℕ} (h : ω ^ q = 1) (a : ℕ) :
    ω ^ a = ω ^ (a % q) := by
  conv_lhs => rw [← Nat.mod_add_div a q, pow_add, pow_mul, h, one_pow, mul_one]

theorem natCast_zmod_eq_of_primitiveRoot_pow_eq {C : Type*} [CommRing C] [IsDomain C] {ω : C} {q : ℕ} (hq : 0 < q)
    (hω : IsPrimitiveRoot ω q) {a b : ℕ} (h : ω ^ a = ω ^ b) : (a : ZMod q) = b := by
  rw [ZMod.natCast_eq_natCast_iff']
  rw [pow_eq_pow_mod_of_pow_eq_one₅ hω.pow_eq_one a, pow_eq_pow_mod_of_pow_eq_one₅ hω.pow_eq_one b] at h
  exact hω.pow_inj (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) h

theorem pow_zmod_val_eq_of_natCast_eq {C : Type*} [Monoid C] {ω : C} {q : ℕ} (h : ω ^ q = 1) (x : ZMod q) (a : ℕ)
    (hx : (a : ZMod q) = x) : ω ^ x.val = ω ^ a := by
  rw [← hx, ZMod.val_natCast, ← pow_eq_pow_mod_of_pow_eq_one₅ h]

theorem kummerHilbert90Cochain_holds : kummerHilbert90Cochain := by
  intro q m F L C G _ _ _ _ _ _ _ π ρ ω B D hq hπ hc hroot hω hfix hD hrel
  classical
  have : NeZero q := ⟨hq.ne'⟩
  have hinj : Function.Injective (algebraMap L C) := (algebraMap L C).injective
  let s : (L ≃ₐ[F] L) → G := fun g => Classical.choose (hπ g)
  have hs : ∀ g, π (s g) = g := fun g => Classical.choose_spec (hπ g)
  have hDq : ∀ σ τ : G, (D σ : L) ^ q * (π σ (D τ : L)) ^ q = (D (σ * τ) : L) ^ q := by
    intro σ τ
    apply hinj
    have h := congrArg (fun x => x ^ q) (hrel σ τ)
    simp only [map_mul, mul_pow] at h
    rw [map_mul, map_pow, map_pow, h, ← pow_mul, mul_comm _ q, pow_mul, hω.pow_eq_one, one_pow,
      one_mul, map_pow]
  let f : (L ≃ₐ[F] L) → Lˣ := fun g => D (s g) ^ q
  have hf : groupCohomology.IsMulCocycle₁ f := by
    intro g h
    have e1 : D (s (g * h)) = D (s g * s h) := hD _ _ (by rw [hs, map_mul, hs, hs])
    ext
    simp only [f, AlgEquiv.smul_units_def, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.coe_map, MonoidHom.coe_coe, e1]
    rw [← hDq (s g) (s h), hs, map_pow, mul_comm]
  obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf
  have hβσ : ∀ σ : G, π σ (β : L) = (D σ : L) ^ q * β := by
    intro σ
    have h1 := hβ (π σ)
    have e1 : D (s (π σ)) = D σ := hD _ _ (hs _)
    rw [div_eq_iff_eq_mul] at h1
    have h2 := congrArg Units.val h1
    simp only [f, e1, AlgEquiv.smul_units_def, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.coe_map, MonoidHom.coe_coe] at h2
    exact h2
  obtain ⟨α, hα⟩ := hroot (algebraMap L C β)
  have hβ0 : algebraMap L C (β : L) ≠ 0 := by
    rw [map_ne_zero]; exact β.ne_zero
  have hα0 : α ≠ 0 := by
    rintro rfl; rw [zero_pow hq.ne'] at hα; exact hβ0 hα.symm
  have hρα0 : ∀ σ : G, ρ σ α ≠ 0 := fun σ => by
    rw [map_ne_zero]; exact hα0
  let ζ : G → C := fun σ => algebraMap L C (D σ : L) * α / ρ σ α
  have hζq : ∀ σ, ζ σ ^ q = 1 := by
    intro σ
    have hρ : ρ σ α ^ q = algebraMap L C ((D σ : L) ^ q * β) := by
      rw [← map_pow, hα, hc, hβσ]
    simp only [ζ, div_pow, mul_pow, hρ, hα, map_mul, map_pow]
    rw [div_self]
    rw [← map_pow, ← map_mul, map_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (D σ).ne_zero) β.ne_zero
  let N : C → ℕ := fun z => if h : ∃ i, i < q ∧ ω ^ i = z then Classical.choose h else 0
  have hN : ∀ z : C, z ^ q = 1 → ω ^ N z = z := by
    intro z hz
    have h : ∃ i, i < q ∧ ω ^ i = z := by
      obtain ⟨i, hi, e⟩ := hω.eq_pow_of_pow_eq_one hz
      exact ⟨i, hi, e⟩
    simp only [N, dif_pos h]
    exact (Classical.choose_spec h).2
  have hfixpow : ∀ (σ : G) (j : ℕ), ρ σ (ω ^ j) = ω ^ j := fun σ j => by
    rw [map_pow, hfix]
  have hζmul : ∀ σ τ : G, ζ σ * ζ τ = ω ^ (((m : ZMod q) * B σ τ).val) * ζ (σ * τ) := by
    intro σ τ
    have hτ : ρ σ (ζ τ) = ζ τ := by
      rw [← hN _ (hζq τ), hfixpow]
    conv_lhs => rw [← hτ]
    simp only [ζ, map_div₀, map_mul, hc]
    rw [← RingAut.mul_apply, ← map_mul ρ]
    have h2 := hrel σ τ
    rw [map_mul] at h2
    field_simp [hρα0]
    exact h2
  refine ⟨fun σ => (N (ζ σ) : ZMod q), α, ⟨(β : L), hα.symm⟩, ?_, ?_⟩
  · intro σ τ h1 h2
    have : D σ = D τ := hD _ _ h1
    simp only [ζ, this, h2]
  · intro σ τ
    have key : ω ^ (N (ζ σ) + N (ζ τ)) = ω ^ (((m : ZMod q) * B σ τ).val + N (ζ (σ * τ))) := by
      rw [pow_add, pow_add, hN _ (hζq σ), hN _ (hζq τ), hN _ (hζq (σ * τ)), hζmul]
    have h3 := natCast_zmod_eq_of_primitiveRoot_pow_eq hq hω key
    push_cast at h3
    rw [ZMod.natCast_zmod_val] at h3
    linear_combination h3

end AbsoluteGrothendieck.GaussFields.ScalarCommutators
