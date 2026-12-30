import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.LocalGlobalPowers.SingleLevel
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.NN
open NumberField IsDedekindDomain

theorem nn_pigeon {t : ℕ} (p : ℕ+ → Fin t → Prop) (h : ∀ M, ∃ ν, p M ν)
    (hd : ∀ M N ν, M ∣ N → p N ν → p M ν) : ∃ ν, ∀ M, p M ν := by
  by_contra hn
  push Not at hn
  choose M hM using hn
  obtain ⟨ν, hν⟩ := h (∏ ν, M ν)
  exact hM ν (hd _ _ ν (Finset.dvd_prod_of_mem M (Finset.mem_univ ν)) hν)

theorem nn_main (h0 : ThinSetClosureProperties) (hS : PowersModDegreeOnePrimes) (hR : DegreeOnePrimeBelowResidue) (hA : SahCyclotomicPowerDescent) (hQ : RootStatement₂) :
    KummerClassOffThinSet := by
  intro k _ _ x t y S hT h
  obtain ⟨W, hW, hsah⟩ := hA k
  have h1 : ∀ M : ℕ+, ∃ ν, ∃ z : kˣ, x.1 M ^ (t.factorial * W) =
      y ν ^ (t.factorial * W) * z ^ (M : ℕ) := by
    intro M
    let F := CyclotomicField M k
    let σ := algebraMap k F
    obtain ⟨ν, β, hβ⟩ := nn_lev h0 hS (x.map (Units.map σ.toMonoidHom))
      (fun ν => Units.map σ.toMonoidHom (y ν)) S hT (fun R hR1 hRS => by
        obtain ⟨v, -, hn, hv, hr⟩ := hR k F σ R hR1
        obtain ⟨ν, a, ha, hy⟩ := h v (by rw [hn]; exact hR1) (by rw [hn]; exact hRS)
        refine ⟨ν, _, hr x a ha, ?_⟩
        have := (hv _).1 hy
        rw [map_sub] at this
        exact this) M (IsCyclotomicExtension.zeta_spec M k F)
    obtain ⟨z, hz⟩ := hsah M F ((x.1 M / y ν) ^ t.factorial) β M.pos (by
      rw [hβ, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, map_pow, map_div₀]
      rfl)
    refine ⟨ν, z, ?_⟩
    rw [← hz, ← pow_mul, ← mul_pow, mul_div_cancel]
  obtain ⟨ν, hν⟩ := nn_pigeon _ h1 (fun M N ν hMN ⟨z, hz⟩ => by
    obtain ⟨w, hw⟩ := x.2 M N hMN
    obtain ⟨c, hc⟩ := PNat.dvd_iff.1 hMN
    refine ⟨z ^ c / w ^ (t.factorial * W), ?_⟩
    rw [hw, hc, mul_pow] at hz
    rw [div_pow, ← mul_div_assoc, ← pow_mul z, mul_comm c, ← hz, ← pow_mul, ← pow_mul,
      mul_comm (t.factorial * W), mul_div_cancel_right])
  have hC : 0 < t.factorial * W := Nat.mul_pos t.factorial_pos hW
  obtain ⟨y', hy', hx⟩ := hQ k x _ _ hC hν
  refine ⟨ν, y' / y ν, isOfFinOrder_iff_pow_eq_one.2 ⟨_, hC, ?_⟩, by rwa [div_mul_cancel]⟩
  rw [div_pow, hy', div_self']

theorem nn_den (hT : TH_Cut) (hN : KummerClassOffThinSet) : CompletedUnitDirichletDensityOne := by
  intro k _ _ x t y P hP h
  refine hN k x t y _ (hT k P hP).1 fun v _ hv => h v ?_
  by_contra hn
  exact hv ⟨v, hn, rfl⟩
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.NN
