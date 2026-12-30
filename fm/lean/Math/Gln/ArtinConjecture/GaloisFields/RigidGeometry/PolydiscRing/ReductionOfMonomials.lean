import Gln.ArtinConjecture.GaloisFields.RigidGeometry.PolydiscRing.ReductionMap
set_option autoImplicit false
noncomputable section
open LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing MvPowerSeries

namespace ArtinGaloisProofs.PointPowerSeriesRing
variable {p : ℕ} [Fact p.Prime] (E : Cf p) {d : ℕ} (t : ℕ)

def md (e : Fin d →₀ ℕ) : Fin d →₀ ℕ := e.mapRange (· % t) (Nat.zero_mod t)

theorem md_apply_eq_mod (e : Fin d →₀ ℕ) (i : Fin d) : md t e i = e i % t := rfl

theorem red_monomial (ht : 0 < t) (D : Fin d ⊕ Fin d →₀ ℕ) (c : OE E) :
    red E t (monomial D c) = monomial ((md t (lo D)).sumElim (hi D + dv t (lo D)))
      (c * (p : OE E) ^ (dv t (lo D)).degree) := by
  classical
  refine MvPowerSeries.ext fun D'' => ?_
  rw [coeff_red, coeff_monomial]
  by_cases hD : D'' = (md t (lo D)).sumElim (hi D + dv t (lo D))
  · subst hD
    have hlt : ∀ i, lo ((md t (lo D)).sumElim (hi D + dv t (lo D))) i < t := fun i => by
      rw [lo_sumElim, md_apply_eq_mod]; exact Nat.mod_lt _ ht
    rw [if_pos hlt, if_pos rfl]
    simp only [lo_sumElim, hi_sumElim]
    have hmd : ∀ i, md t (lo D) i < t := fun i => Nat.mod_lt _ ht
    rw [RescaledSubstCoeff, exponentDiv_add_smul t ht _ _ hmd, Finset.sum_eq_single (hi D)]
    · have e1 : md t (lo D) + t • (hi D + dv t (lo D)) - t • hi D = lo D := by
        ext i
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, md_apply_eq_mod,
          exponentDiv_apply, mul_add]
        have := Nat.mod_add_div (lo D i) t
        omega
      rw [e1, sumElim_lo_hi, coeff_monomial, if_pos rfl, add_tsub_cancel_left]
    · intro q _ hq
      rw [coeff_monomial, if_neg, zero_mul]
      intro h
      exact hq (by rw [← h, hi_sumElim])
    · intro h
      exact absurd (Finset.mem_Iic.2 le_self_add) h
  · rw [if_neg hD]
    split_ifs with hlt
    · refine Finset.sum_eq_zero fun q hq => ?_
      rw [coeff_monomial, if_neg, zero_mul]
      intro h
      apply hD
      rw [exponentDiv_add_smul t ht _ _ hlt] at hq
      have hq' := Finset.mem_Iic.1 hq
      have h1 : hi D = q := by rw [← h, hi_sumElim]
      have h2 : lo D = lo D'' + t • hi D'' - t • q := by rw [← h, lo_sumElim]
      have key : ∀ i, lo D i = lo D'' i + t * (hi D'' i - q i) := fun i => by
        have := congrArg (fun f => f i) h2
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
        have h3 : q i ≤ hi D'' i := hq' i
        rw [this, Nat.mul_sub]
        have : t * q i ≤ t * hi D'' i := Nat.mul_le_mul_left t h3
        omega
      rw [← sumElim_lo_hi D'']
      congr 1
      · ext i
        rw [md_apply_eq_mod, key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlt i)]
      · ext i
        rw [Finsupp.add_apply, exponentDiv_apply, key, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt (hlt i),
          zero_add, h1]
        have h3 : q i ≤ hi D'' i := hq' i
        omega
    · rfl

end ArtinGaloisProofs.PointPowerSeriesRing
