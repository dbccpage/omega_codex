import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.DivisibilityTorsionPairing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.ZetaFunction.CanonicalDegreeDivisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.ZetaFunction.NumeratorFactorisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.DivisorCounting.EulerProduct
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.NormSurjective

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ClassGroupPTorsion PowerSeries

theorem coeff_zeta_numerator_two_mul_eq_pow {K : Type} [Field K] (Q : K) (hQ : Q ≠ 1) (g : ℕ) (hh : K) (a : ℕ → K) (h0 : a 0 = 1)
    (hcls : ∀ n : ℕ, 2 * g ≤ n + 1 → a n * (Q - 1) = hh * (Q ^ (n + 1 - g) - 1))
    (hcan : ∀ j : ℕ, g = j + 1 → a (2 * j) * (Q - 1) = hh * (Q ^ j - 1) + (Q ^ (j + 1) - 1 - (Q ^ j - 1))) :
    coeff (2 * g) (mk a * (1 - C Q * X) * (1 - C 1 * X)) = Q ^ g := by
  cases g with
  | zero => simp [h0]
  | succ j =>
    have h1 := coeff_mul_one_sub_C_mul_X_eq_of_le Q hQ _ hh a hcls (2 * j + 1 + 1) (by omega)
    have h2 := hcls (2 * j + 1) (by omega)
    have h3 := hcan j rfl
    rw [show 2 * j + 1 + 1 - (j + 1) = j + 1 by omega] at h2
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, coeff_succ_mul_one_sub_C_mul_X, h1, coeff_succ_mul_one_sub_C_mul_X, coeff_mk, coeff_mk]
    refine mul_right_cancel₀ (sub_ne_zero.2 hQ) ?_
    linear_combination Q * h3 - h2

theorem classNumbersFromZeta_holds : ClassNumbersFromZetaFunction := by
  intro X σ P0 Pr q g K Ω _ _ _ hq h0 hdg hfix hc hK hdK hcan
  have hQ : ∀ r : ℕ, 1 ≤ r → 2 ≤ q ^ r := fun r hr => Nat.one_lt_pow (by omega) hq
  have h0' : ∀ r : ℕ, (σ ^ r) P0 = P0 := fun r => Equiv.Perm.pow_apply_eq_self_of_apply_eq_self h0 r
  have hfix' : ∀ r : ℕ, 1 ≤ r → ∀ m : ℕ, 1 ≤ m → {x : X | ((σ ^ r) ^ m) x = x}.Finite := fun r hr m hm => by
    rw [← pow_mul]; exact hfix _ (Nat.mul_pos hr hm)
  have hcnt := fun r hr => mul_ncard_effective_eq_sum zn (σ ^ r) Ω (hfix' r hr)
  have hcls := fun r hr => zc X (σ ^ r) P0 Pr (q ^ r) g (hQ r hr) (h0' r) hdg (hcnt r hr).1 (hc r hr)
  have hcl : ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, 2 * g ≤ n + 1 → ((Eff (σ ^ r) n).ncard : Ω) * ((q : Ω) ^ r - 1) =
      (Nat.card (InvariantDegreeZeroClasses (σ ^ r) Pr) : Ω) * (((q : Ω) ^ r) ^ (n + 1 - g) - 1) := fun r hr n hn => by
    have := congrArg (Int.cast : ℤ → Ω) ((hcls r hr).2 n hn).1
    push_cast at this
    exact this
  obtain ⟨s, hs, e1, he⟩ := zeta_zeta (K := Ω) q hq g (fun r n => ((Eff (σ ^ r) n).ncard : Ω))
    (fun m => ({x : X | (σ ^ m) x = x}.ncard : Ω)) (fun r => (Nat.card (InvariantDegreeZeroClasses (σ ^ r) Pr) : Ω))
    (fun r hr => ⟨(hcnt r hr).2.1, fun n => by simpa only [pow_mul] using (hcnt r hr).2.2 n⟩) hcl
  have hq1 : (q : Ω) ^ 1 ≠ 1 := fun e => by
    have : q ^ 1 = 1 := by exact_mod_cast e
    rw [pow_one] at this
    omega
  have hl := coeff_zeta_numerator_two_mul_eq_pow _ hq1 g _ (fun n => ((Eff (σ ^ 1) n).ncard : Ω)) (hcnt 1 le_rfl).2.1 (hcl 1 le_rfl)
    fun j hj => by
      subst hj
      have hF := (hcnt 1 le_rfl).1 (2 * j)
      have hf := (hcls 1 le_rfl).1
      simp only [pow_one] at hF hf ⊢
      have h := ncard_effective_mul_eq_card_classes_mul_add h0 hdg (2 * j) hF K hK (by rw [hdK]; push_cast; ring) _ _ _
        fun E h1 h2 => hcan E (by omega) h1 (by rw [h2]; push_cast; ring)
      have := congrArg (Int.cast : ℤ → Ω) h
      rw [Nat.add_sub_cancel] at this
      push_cast at this
      exact this
  rw [e1, pow_one] at hl
  have hne : (q : Ω) ^ g ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
  have hcard : s.card = 2 * g := by
    by_contra h
    exact hne (hl.symm.trans (coeff_prod_one_sub_C_mul_X_eq_zero s _ (by omega)))
  refine ⟨s, hcard, ?_, isIntegral_of_map_eq_prod_one_sub_C_mul_X s (mk (fun n => ((Eff (σ ^ 1) n).ncard : ℤ)) * (1 - C ((q : ℤ) ^ 1) * PowerSeries.X) *
    (1 - C 1 * PowerSeries.X)) (by simp [invariant_effective_zero]) ?_, fun r hr => ⟨(hcls r hr).1, he r hr⟩⟩
  · have h := coeff_card_prod_one_sub_C_mul_X s
    rw [hcard, hl, pow_mul, neg_one_sq, one_pow, one_mul] at h
    exact h.symm
  · rw [← e1]
    have : map (Int.castRingHom Ω) (mk fun n => ((Eff (σ ^ 1) n).ncard : ℤ)) =
        mk fun n => ((Eff (σ ^ 1) n).ncard : Ω) := by
      ext n; rw [coeff_map, coeff_mk, coeff_mk]; simp
    rw [map_mul, map_mul, this]
    simp

end AbsoluteGrothendieck.PicTorsionPairing
