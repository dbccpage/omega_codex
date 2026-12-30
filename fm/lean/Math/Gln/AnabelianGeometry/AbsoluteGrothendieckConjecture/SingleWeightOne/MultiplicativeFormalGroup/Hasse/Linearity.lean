import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Hasse.Derivatives

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open MvPowerSeries Finset

noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

theorem mvHasseDerivCommRing_zero (f : MvPowerSeries (Fin n) R) : mvHasseDerivCommRing 0 f = f := by
  ext J
  simp [coeff_hs]

theorem mvHasseDerivCommRing_add (I : Fin n →₀ ℕ) (f g : MvPowerSeries (Fin n) R) :
    mvHasseDerivCommRing I (f + g) = mvHasseDerivCommRing I f + mvHasseDerivCommRing I g := by
  ext J
  simp [coeff_hs, mul_add]

theorem mvHasseDerivCommRing_sub (I : Fin n →₀ ℕ) (f g : MvPowerSeries (Fin n) R) :
    mvHasseDerivCommRing I (f - g) = mvHasseDerivCommRing I f - mvHasseDerivCommRing I g := by
  ext J
  simp [coeff_hs, mul_sub]

theorem mvHasseDerivCommRing_C_mul (I : Fin n →₀ ℕ) (c : R) (f : MvPowerSeries (Fin n) R) :
    mvHasseDerivCommRing I (C c * f) = C c * mvHasseDerivCommRing I f := by
  ext J
  simp only [coeff_hs, coeff_C_mul]
  ring

theorem mvHasseDerivCommRing_one (I : Fin n →₀ ℕ) :
    mvHasseDerivCommRing I (1 : MvPowerSeries (Fin n) R) = if I = 0 then 1 else 0 := by
  classical
  split_ifs with hI
  · subst hI; exact mvHasseDerivCommRing_zero 1
  · ext J
    rw [coeff_hs, coeff_one, if_neg, mul_zero, map_zero]
    intro h
    apply hI
    have := congrArg (fun K : Fin n →₀ ℕ => K) h
    ext i
    have hi := congrArg (fun K : Fin n →₀ ℕ => K i) h
    simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hi
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega

theorem mvHasseDerivCommRing_sum (I : Fin n →₀ ℕ) {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin n) R) :
    mvHasseDerivCommRing I (∑ k ∈ s, f k) = ∑ k ∈ s, mvHasseDerivCommRing I (f k) := by
  ext J
  simp [coeff_hs, Finset.mul_sum]

theorem mvHasseDerivCommRing_pderiv (I : Fin n →₀ ℕ) (i : Fin n) (f : MvPowerSeries (Fin n) R) :
    mvHasseDerivCommRing I (pderiv (R := R) i f) = pderiv (R := R) i (mvHasseDerivCommRing I f) := by
  classical
  ext J
  rw [coeff_hs, coeff_pderiv, coeff_pderiv, coeff_hs]
  have e : J + I + Finsupp.single i 1 = J + Finsupp.single i 1 + I := by abel
  rw [e]
  have hprod : (∏ k, (((J k + I k).choose (I k) : ℕ) : R)) * (((J + I) i : ℕ) + 1 : R) =
      (∏ k, ((((J + Finsupp.single i 1 : Fin n →₀ ℕ) k + I k).choose (I k) : ℕ) : R)) * ((J i : R) + 1) := by
    have hrest : ∀ k ∈ Finset.univ.erase i, (((J k + I k).choose (I k) : ℕ) : R) =
        ((((J + Finsupp.single i 1 : Fin n →₀ ℕ) k + I k).choose (I k) : ℕ) : R) := by
      intro k hk
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hk), add_zero]
    have hnat : (J i + I i).choose (I i) * (J i + I i + 1) = (J i + 1 + I i).choose (I i) * (J i + 1) := by
      have h2 := Nat.choose_mul_succ_eq (J i + I i) (I i)
      rw [show J i + I i + 1 - I i = J i + 1 by omega] at h2
      rw [h2, show J i + 1 + I i = J i + I i + 1 by ring]
    have hR : ((((J i + I i).choose (I i) : ℕ) : R)) * (((J i + I i : ℕ) : R) + 1) =
        (((J i + 1 + I i).choose (I i) : ℕ) : R) * ((J i : R) + 1) := by
      have := congrArg (Nat.cast : ℕ → R) hnat
      push_cast at this ⊢
      exact this
    have hFi : ((((J + Finsupp.single i 1 : Fin n →₀ ℕ) i + I i).choose (I i) : ℕ) : R) =
        (((J i + 1 + I i).choose (I i) : ℕ) : R) := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Finset.prod_congr rfl hrest, hFi, Finsupp.add_apply]
    calc (((J i + I i).choose (I i) : ℕ) : R) *
          (∏ k ∈ Finset.univ.erase i, ((((J + Finsupp.single i 1 : Fin n →₀ ℕ) k + I k).choose (I k) : ℕ) : R)) *
          (((J i + I i : ℕ) : R) + 1)
        = ((((J i + I i).choose (I i) : ℕ) : R) * (((J i + I i : ℕ) : R) + 1)) *
          (∏ k ∈ Finset.univ.erase i, ((((J + Finsupp.single i 1 : Fin n →₀ ℕ) k + I k).choose (I k) : ℕ) : R)) := by ring
      _ = ((((J i + 1 + I i).choose (I i) : ℕ) : R) * ((J i : R) + 1)) *
          (∏ k ∈ Finset.univ.erase i, ((((J + Finsupp.single i 1 : Fin n →₀ ℕ) k + I k).choose (I k) : ℕ) : R)) := by rw [hR]
      _ = _ := by ring
  calc (∏ k, (((J k + I k).choose (I k) : ℕ) : R)) * (coeff (J + Finsupp.single i 1 + I) f * (((J + I) i : ℕ) + 1 : R))
      = ((∏ k, (((J k + I k).choose (I k) : ℕ) : R)) * (((J + I) i : ℕ) + 1 : R)) *
          coeff (J + Finsupp.single i 1 + I) f := by ring
    _ = ((∏ k, ((((J + Finsupp.single i 1 : Fin n →₀ ℕ) k + I k).choose (I k) : ℕ) : R)) * ((J i : R) + 1)) *
          coeff (J + Finsupp.single i 1 + I) f := by rw [hprod]
    _ = _ := by ring

theorem pderiv_hs (I : Fin n →₀ ℕ) (i : Fin n) (f : MvPowerSeries (Fin n) R) :
    pderiv (R := R) i (mvHasseDerivCommRing I f) = C ((I i : R) + 1) * mvHasseDerivCommRing (I + Finsupp.single i 1) f := by
  classical
  ext J
  rw [coeff_pderiv, coeff_hs, coeff_C_mul, coeff_hs]
  have e : J + Finsupp.single i 1 + I = J + (I + Finsupp.single i 1) := by abel
  rw [e]
  have hrest : ∀ k ∈ Finset.univ.erase i,
      (((((J + Finsupp.single i 1 : Fin n →₀ ℕ) k + I k).choose (I k)) : ℕ) : R) =
        ((((J k + (I + Finsupp.single i 1 : Fin n →₀ ℕ) k).choose ((I + Finsupp.single i 1 : Fin n →₀ ℕ) k)) : ℕ) : R) := by
    intro k hk
    simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hk), add_zero]
  have hnat : (J i + 1 + I i).choose (I i) * (J i + 1) = (J i + (I i + 1)).choose (I i + 1) * (I i + 1) := by
    have h := Nat.choose_succ_right_eq (J i + 1 + I i) (I i)
    rw [show J i + 1 + I i - I i = J i + 1 by omega] at h
    rw [← h, show J i + 1 + I i = J i + (I i + 1) by ring]
  have hR : ((((J i + 1 + I i).choose (I i)) : ℕ) : R) * ((J i : R) + 1) =
      ((I i : R) + 1) * ((((J i + (I i + 1)).choose (I i + 1)) : ℕ) : R) := by
    have := congrArg (Nat.cast : ℕ → R) hnat
    push_cast at this ⊢
    rw [this]; ring
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Finset.prod_congr rfl hrest]
  have h1 : (J + Finsupp.single i 1 : Fin n →₀ ℕ) i = J i + 1 := by simp
  have h2 : (I + Finsupp.single i 1 : Fin n →₀ ℕ) i = I i + 1 := by simp
  rw [h1, h2]
  calc ((((J i + 1 + I i).choose (I i)) : ℕ) : R) * (∏ k ∈ Finset.univ.erase i,
        ((((J k + (I + Finsupp.single i 1 : Fin n →₀ ℕ) k).choose ((I + Finsupp.single i 1 : Fin n →₀ ℕ) k)) : ℕ) : R)) *
        coeff (J + (I + Finsupp.single i 1)) f * ((J i : R) + 1)
      = (((((J i + 1 + I i).choose (I i)) : ℕ) : R) * ((J i : R) + 1)) * (∏ k ∈ Finset.univ.erase i,
        ((((J k + (I + Finsupp.single i 1 : Fin n →₀ ℕ) k).choose ((I + Finsupp.single i 1 : Fin n →₀ ℕ) k)) : ℕ) : R)) *
        coeff (J + (I + Finsupp.single i 1)) f := by ring
    _ = (((I i : R) + 1) * ((((J i + (I i + 1)).choose (I i + 1)) : ℕ) : R)) * (∏ k ∈ Finset.univ.erase i,
        ((((J k + (I + Finsupp.single i 1 : Fin n →₀ ℕ) k).choose ((I + Finsupp.single i 1 : Fin n →₀ ℕ) k)) : ℕ) : R)) *
        coeff (J + (I + Finsupp.single i 1)) f := by rw [hR]
    _ = _ := by ring

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
