import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Universal.Quadrics

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Family
open MumfordTateTateForms MumfordTateTateForms.LG Universal

theorem familyOfChart : FamilyOfChart := by
  intro g l b K₀ C _ prime odd hb dvd fin roots ne
  have : NeZero b := ⟨hb⟩
  have hζ : zeta32 ∈ IntegersAwayFrom₂ K₀ b := Subring.subset_closure (.inr
    ⟨roots _ (by rw [pow_mul, isPrimitiveRoot_zeta32.pow_eq_one, one_pow]),
      isPrimitiveRoot_zeta32.isIntegral (by simp)⟩)
  have h2 : (2⁻¹ : ℂ) ∈ IntegersAwayFrom₂ K₀ b := by
    obtain ⟨m, e⟩ := (dvd_mul_right 2 l).trans dvd
    have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (e ▸ hb))
    rw [show (2⁻¹ : ℂ) = m * (b : ℂ)⁻¹ by simp [e, hm]]
    exact mul_mem (natCast_mem _ m) (Subring.subset_closure (.inl rfl))
  obtain ⟨Z, R, -, left, right⟩ := LevelRing.Z.exists_lin g
  have hZ : IsCoordinates Z := ⟨Function.LeftInverse.injective fun τ => (left τ).1,
    fun τ => (left τ).2, fun M h => ⟨_, right M h⟩⟩
  have base := bas (C := C) hZ ⟨prime.odd_of_ne_two odd, hb, dvd,
    roots _ (by exact_mod_cast LevelRing.I.exp_two_pi_I_one_div_pow (32 * l) (by simp [prime.ne_zero]))⟩ ne
  obtain ⟨A, B, S, standard, fam, system⟩ := exists_reframe (std hζ h2 hZ fin) base (rel C Z hζ h2)
    (hasQuadrics C Z hζ h2) (hasDuplication C Z hζ h2 base.pre)
    (fun _ => parameters_none C Z hζ h2) fun _ h => parameters_parity C Z hζ h2 h.1
  exact ⟨_, Z, standard, fam, ⟨_, system⟩, rfl, rfl, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

end MainClauses.AnabelianReciprocity.ProP.Family
