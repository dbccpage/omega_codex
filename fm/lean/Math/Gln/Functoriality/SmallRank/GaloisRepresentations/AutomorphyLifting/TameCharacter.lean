import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.LocalHypotheses
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting

open scoped NumberField
open IsDedekindDomain CharactersWithLocalConditions NumberField IntermediateField

namespace AutomorphyLiftingStatement

theorem tameExists : TameExists := by
  intro P q t hP hq ht hqt hqP
  have : NeZero t := ⟨ht.ne_zero⟩
  have htP : (t : Zb) ∉ P := fun h => hqt (prime_unique hP.ne_top hq ht hqP h)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (q : Qb) ht.pos
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb t
  have hq0 : (q : Qb) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hα0 : α ≠ 0 := by rintro rfl; exact hq0 (by rw [← hα, zero_pow ht.ne_zero])
  have hr : ∀ g : G, (g α / α) ^ t = 1 := fun g => by
    rw [div_pow, ← map_pow, hα, map_natCast, div_self hq0]
  have hfix : ∀ z : Qb, z ^ t = 1 → ∀ g ∈ Ine P, g z = z := fun z hz g hg => by
    let y : Zb := ⟨z, IsIntegral.of_pow ht.pos (hz ▸ isIntegral_one)⟩
    exact congrArg (fun y : Zb => (y : Qb))
      (inertia_smul_rootOfUnity₃ (z := y) htP (RingOfIntegers.ext hz) hg)
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  have h0 : ∀ g : G, φ (g α / α) ≠ 0 := fun g => by simp [hα0]
  refine ⟨fun g => Units.mk0 _ (h0 g), fun a ha b _ => Units.ext ?_, fun g => Units.ext ?_, ?_,
    ℚ⟮α⟯, fd_adjoin α, fun g hg => Units.ext ?_⟩
  · change φ _ = φ _ * φ _
    rw [← map_mul, ← hfix _ (hr b) a ha, map_div₀ a, AlgEquiv.mul_apply]
    have : a α ≠ 0 := by simpa using hα0
    congr 1; field_simp
  · change φ _ ^ t = 1
    rw [← map_pow, hr, map_one]
  · by_contra! h
    have hI : ∀ g ∈ Ine P, g α = α := fun g hg => by
      have := φ.injective ((congrArg Units.val (h g hg)).trans (map_one φ).symm)
      exact (div_eq_one_iff_eq hα0).1 this
    have := fd_adjoin α; have := fd_adjoin ζ
    have : FiniteDimensional ℚ ↥(ℚ⟮α⟯ ⊔ ℚ⟮ζ⟯) := finiteDimensional_sup _ _
    have := nf ⊥
    have hG : GalOver ⊥ (ℚ⟮α⟯ ⊔ ℚ⟮ζ⟯) := ⟨bot_le, fun g _ s hs => by
      rw [Gal_sup, Subgroup.mem_inf, mem_Gal_adjoin, mem_Gal_adjoin] at hs ⊢
      obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (hr g⁻¹)
      obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one (ξ := g⁻¹ ζ) (by
        rw [← map_pow, hζ.pow_eq_one, map_one])
      rw [eq_div_iff hα0] at hi
      have e1 : s (g⁻¹ α) = g⁻¹ α := by rw [← hi, map_mul, map_pow, hs.1, hs.2]
      have e2 : s (g⁻¹ ζ) = g⁻¹ ζ := by rw [← hj, map_pow, hs.2]
      simp only [AlgEquiv.mul_apply, e1, e2]
      simp⟩
    let u : (⊥ : Fld)ˣ := Units.mk0 q (by exact_mod_cast hq.ne_zero)
    have h1 := dvd_ord hG (P := P) (r := t) (fun g hg => by
      rw [Gal_sup, Subgroup.mem_inf, mem_Gal_adjoin, mem_Gal_adjoin]
      exact ⟨hI g hg.1, hfix ζ hζ.pow_eq_one g hg.1⟩) u
      ((le_sup_left : ℚ⟮α⟯ ≤ _) (mem_adjoin_simple_self ℚ α)) (by simpa [u] using hα)
    let e : 𝓞 (⊥ : Fld) ≃+* ℤ :=
      (RingOfIntegers.mapRingEquiv (botEquiv ℚ Qb).toRingEquiv).trans Rat.ringOfIntegersEquiv
    have hp : Prime (q : 𝓞 (⊥ : Fld)) := by
      rw [← MulEquiv.prime_iff e.toMulEquiv]
      change Prime (e q)
      rw [map_natCast]; exact Nat.prime_iff_prime_int.1 hq
    have h2 : (placeUnderMaximalIdeal₃ ⊥ P).asIdeal = Ideal.span {(q : 𝓞 (⊥ : Fld))} :=
      (((Ideal.span_singleton_prime hp.ne_zero).2 hp).isMaximal (by simpa using hp.ne_zero)).eq_of_le
        (placeUnderMaximalIdeal₃ ⊥ P).isPrime.ne_top (by
          rw [Ideal.span_singleton_le_iff_mem]; exact (nat_mem_under ⊥ P q).2 hqP) |>.symm
    have h3 : (placeUnderMaximalIdeal₃ ⊥ P).valuation (⊥ : Fld) (u : (⊥ : Fld)) = WithZero.exp (-1 : ℤ) := by
      rw [← HeightOneSpectrum.intValuation_singleton _ hp.ne_zero h2,
        ← HeightOneSpectrum.valuation_of_algebraMap (K := (⊥ : Fld))]
      rfl
    rw [ord, h3, WithZero.log_exp, neg_neg] at h1
    exact ht.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)
  · change φ _ = 1
    rw [mem_Gal_adjoin.1 hg.2, div_self hα0, map_one]

end AutomorphyLiftingStatement
