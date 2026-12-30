import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.KummerTheory.InertiaFixesQuotient

namespace AbsoluteGrothendieck.LocalLinesDensityOne.MarkedKummerTheory
open Polynomial AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.Un
noncomputable section
set_option synthInstance.maxHeartbeats 200000

theorem character_eq_kummer_of_unramified : Kum_Cut := by
  intro K _ _ Ω _ _ _ _ _ n y M ζ χ r ν O hy hζ hχ hu hc γ hγ
  classical
  obtain ⟨b, hb0, hb⟩ := exists_kummer_element_hilbert90 hζ hχ
  set B := ∏ c : Fin n, r c ^ (χ (ν c)).val with hBd
  have hB0 : B ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ ↦
    pow_ne_zero _ (root_X_sub_algebraic_ne_zero (isAlgebraic_algebraMap (y c)) (hc c).2.2.1)
  have : IsGalois (RatFunc (AA K Ω)) Ω := ge_gal
  have hfix : ∀ σ : Ω ≃ₐ[RatFunc (AA K Ω)] Ω, σ ((b / B) ^ (M : ℕ)) = (b / B) ^ (M : ℕ) := by
    intro σ
    have hσB : σ (B ^ (M : ℕ)) = B ^ (M : ℕ) := by
      rw [hBd, ← Finset.prod_pow, map_prod]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      rw [← pow_mul, mul_comm, pow_mul, map_pow, (hc c).2.2.1, map_sub, algEquiv_fixes_ratFunc_base,
        IsScalarTower.algebraMap_apply K (RatFunc K) Ω, algEquiv_fixes_ratFunc_base]
    rw [div_pow, map_div₀, hσB, map_pow, hb σ, mul_pow, ← pow_mul, mul_comm _ (M : ℕ), pow_mul,
      hζ.pow_eq_one, one_pow, one_mul]
  obtain ⟨g, hg⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed _).2 hfix)
  have hb1 : b / B ≠ 0 := div_ne_zero hb0 hB0
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at hg
    exact hb1 (pow_eq_zero_iff M.ne_zero |>.1 hg.symm)
  have hdiv : ∀ a : AA K Ω, (M : ℕ) ∣ g.num.rootMultiplicity a ∧ (M : ℕ) ∣ g.denom.rootMultiplicity a := by
    intro a
    obtain ⟨O', σ, s, hO', hσ, hs, hσs, hσb⟩ := exists_inertia_fixing_root_quotient hy hζ hu hc hb a
    obtain ⟨p, ep, hp⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g.num (RatFunc.num_ne_zero hg0) a
    obtain ⟨q, eq, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g.denom g.denom_ne_zero a
    have hp' : p.eval a ≠ 0 := fun h ↦ hp (dvd_iff_isRoot.2 h)
    have hq' : q.eval a ≠ 0 := fun h ↦ hq (dvd_iff_isRoot.2 h)
    have hrel : (b / B) ^ (M : ℕ) * ev K Ω ((X - C a) ^ (g.denom.rootMultiplicity a) * q) =
        ev K Ω ((X - C a) ^ (g.num.rootMultiplicity a) * p) := by
      rw [← ep, ← eq, ← hg, algebraMap_eq_ev_num_div_denom, div_mul_cancel₀ _ (ge_ev_ne K Ω g.denom_ne_zero)]
    have hz := pow_eq_pow_of_inertia_fixed hO' hσ hs hσs hb1 hσb hp' hq' hrel
    have hco : g.num.rootMultiplicity a = 0 ∨ g.denom.rootMultiplicity a = 0 := by
      by_contra hne
      push Not at hne
      apply not_isUnit_X_sub_C a
      refine (RatFunc.isCoprime_num_denom g).isUnit_of_dvd' ?_ ?_
      · rw [ep]; exact dvd_mul_of_dvd_left (dvd_pow_self _ hne.1) _
      · rw [eq]; exact dvd_mul_of_dvd_left (dvd_pow_self _ hne.2) _
    rcases hco with h0 | h0
    · rw [h0, pow_zero] at hz
      exact ⟨by rw [h0]; exact dvd_zero _, (hζ.pow_eq_one_iff_dvd _).1 hz.symm⟩
    · rw [h0, pow_zero] at hz
      exact ⟨(hζ.pow_eq_one_iff_dvd _).1 hz, by rw [h0]; exact dvd_zero _⟩
  have hfixG := geometric_fixes_root_of_dvd_rootMultiplicity hb1 hg (fun a ↦ (hdiv a).1) (fun a ↦ (hdiv a).2) γ hγ
  have hbγ : γ b = ζ ^ (χ γ).val * b := by
    have e := hb (kap γ hγ)
    rw [ge_iota_kap] at e
    exact e
  have hγB0 : γ B ≠ 0 := (_root_.map_ne_zero _).2 hB0
  rw [map_div₀, hbγ, div_eq_div_iff hγB0 hB0] at hfixG
  apply mul_left_cancel₀ hb0
  linear_combination -hfixG

end
end AbsoluteGrothendieck.LocalLinesDensityOne.MarkedKummerTheory
