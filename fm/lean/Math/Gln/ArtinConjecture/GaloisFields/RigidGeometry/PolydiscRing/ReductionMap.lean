import Gln.ArtinConjecture.GaloisFields.RigidGeometry.PolydiscRing.MaximalIdealNilpotent
set_option autoImplicit false
noncomputable section
open LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing MvPowerSeries

namespace ArtinGaloisProofs.PointPowerSeriesRing
variable {p : ℕ} [Fact p.Prime] (E : Cf p) {d : ℕ} (t : ℕ)

def lo (D : Fin d ⊕ Fin d →₀ ℕ) : Fin d →₀ ℕ := D.comapDomain Sum.inl Sum.inl_injective.injOn
def hi (D : Fin d ⊕ Fin d →₀ ℕ) : Fin d →₀ ℕ := D.comapDomain Sum.inr Sum.inr_injective.injOn

@[simp] theorem lo_sumElim (r q : Fin d →₀ ℕ) : lo (r.sumElim q) = r := by simp [lo]
@[simp] theorem hi_sumElim (r q : Fin d →₀ ℕ) : hi (r.sumElim q) = q := by simp [hi]
theorem sumElim_lo_hi (D : Fin d ⊕ Fin d →₀ ℕ) : (lo D).sumElim (hi D) = D := by
  ext (i | i) <;> rfl

theorem degree_sumElim (r q : Fin d →₀ ℕ) : (r.sumElim q).degree = r.degree + q.degree := by
  simp only [Finsupp.degree_eq_sum, Fintype.sum_sum_type, Finsupp.sumElim_inl, Finsupp.sumElim_inr]

theorem degree_lo_hi (D : Fin d ⊕ Fin d →₀ ℕ) : D.degree = (lo D).degree + (hi D).degree := by
  conv_lhs => rw [← sumElim_lo_hi D]
  exact degree_sumElim _ _

def red (g : MvPowerSeries (Fin d ⊕ Fin d) (OE E)) : MvPowerSeries (Fin d ⊕ Fin d) (OE E) :=
  fun D => if ∀ i, lo D i < t then RescaledSubstCoeff E t g (lo D + t • hi D) else 0

theorem coeff_red (g : MvPowerSeries (Fin d ⊕ Fin d) (OE E)) (D : Fin d ⊕ Fin d →₀ ℕ) :
    coeff D (red E t g) = if ∀ i, lo D i < t then RescaledSubstCoeff E t g (lo D + t • hi D) else 0 := rfl

theorem Rc_sub (g h : MvPowerSeries (Fin d ⊕ Fin d) (OE E)) (e : Fin d →₀ ℕ) :
    RescaledSubstCoeff E t (g - h) e = RescaledSubstCoeff E t g e - RescaledSubstCoeff E t h e := by
  simp only [RescaledSubstCoeff, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem red_sub (g h : MvPowerSeries (Fin d ⊕ Fin d) (OE E)) :
    red E t (g - h) = red E t g - red E t h := by
  refine MvPowerSeries.ext fun D => ?_
  rw [map_sub, coeff_red, coeff_red, coeff_red, Rc_sub]
  split_ifs <;> simp

theorem red_add (g h : MvPowerSeries (Fin d ⊕ Fin d) (OE E)) :
    red E t (g + h) = red E t g + red E t h := by
  have := red_sub E t (g + h) h
  rw [add_sub_cancel_right] at this
  rw [this, sub_add_cancel]

theorem Rc_eq_zero (ht : 0 < t) {g : MvPowerSeries (Fin d ⊕ Fin d) (OE E)} (hg : psi E t ht g = 0)
    (e : Fin d →₀ ℕ) : RescaledSubstCoeff E t g e = 0 := by
  have h := coeff_psi' E t ht g e
  rw [hg, map_zero] at h
  have h2 : toE E (RescaledSubstCoeff E t g e) = 0 := by
    rcases mul_eq_zero.1 h.symm with h1 | h1
    · exact h1
    · exact absurd h1 (pow_ne_zero _ (inv_ne_zero (p_ne E)))
  exact integers_toField_injective E (h2.trans (map_zero _).symm)

theorem red_eq_zero (ht : 0 < t) {g : MvPowerSeries (Fin d ⊕ Fin d) (OE E)} (hg : psi E t ht g = 0) :
    red E t g = 0 :=
  MvPowerSeries.ext fun D => by
    rw [coeff_red, Rc_eq_zero E t ht hg]
    simp

theorem red_small (ht : 0 < t) (M : ℕ) {u : MvPowerSeries (Fin d ⊕ Fin d) (OE E)}
    (hu : ∀ D : Fin d ⊕ Fin d →₀ ℕ, D.degree < t * M → coeff D u = 0) :
    red E t u ∈ maximalIdeal (MvPowerSeries (Fin d ⊕ Fin d) (OE E)) ^ M := by
  refine mem_of_coeff fun D hD => ?_
  rw [coeff_red]
  split_ifs with hlt
  · have hz : RescaledSubstCoeff E t u (lo D + t • hi D) = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hq' := (le_exponentDiv_iff t ht).1 (Finset.mem_Iic.1 hq)
      have h1 : (lo D + t • hi D - t • q).degree + (t • q).degree = (lo D + t • hi D).degree := by
        rw [← map_add, tsub_add_cancel_of_le hq']
      have h2 := degree_lo_hi D
      simp only [map_add, map_nsmul, smul_eq_mul] at h1
      have h3 : (lo D).degree + t * (hi D).degree < t * M := by
        have : t * D.degree < t * M := Nat.mul_lt_mul_of_pos_left hD ht
        have : (lo D).degree ≤ t * (lo D).degree := Nat.le_mul_of_pos_left _ ht
        rw [h2, mul_add] at *
        omega
      have h4 : q.degree ≤ t * q.degree := Nat.le_mul_of_pos_left _ ht
      rw [hu _ (by rw [degree_sumElim]; omega), zero_mul]
    rw [hz]; exact zero_mem _
  · exact zero_mem _

end ArtinGaloisProofs.PointPowerSeriesRing
