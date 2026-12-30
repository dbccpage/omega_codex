import Gln.ArtinConjecture.GaloisFields.RigidGeometry.PolydiscRing.Substitution
set_option autoImplicit false
noncomputable section
open LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing MvPowerSeries

namespace ArtinGaloisProofs.PointPowerSeriesRing
variable {p : ℕ} [Fact p.Prime] (E : Cf p) {d : ℕ} (t : ℕ)

theorem p_ne : (p : E) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem coe_integersToField₂ (o : OE E) : ((toE E o : E) : Ql p) = (o : Ql p) := rfl

def RescaledSubstCoeff (g : MvPowerSeries (Fin d ⊕ Fin d) (OE E)) (e : Fin d →₀ ℕ) : OE E :=
  ∑ q ∈ Finset.Iic (dv t e), coeff ((e - t • q).sumElim q) g * (p : OE E) ^ (dv t e - q).degree

theorem coeff_psi' (ht : 0 < t) (g : MvPowerSeries (Fin d ⊕ Fin d) (OE E)) (e : Fin d →₀ ℕ) :
    coeff e (psi E t ht g) = toE E (RescaledSubstCoeff E t g e) * ((p : E)⁻¹) ^ (dv t e).degree := by
  rw [coeff_psi, RescaledSubstCoeff, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  have h1 : (dv t e).degree = q.degree + (dv t e - q).degree := by
    rw [← map_add, add_tsub_cancel_of_le (Finset.mem_Iic.1 hq)]
  rw [map_mul, map_pow, map_natCast, h1, pow_add, mul_assoc]
  congr 1
  rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ (p_ne E), one_pow, mul_one]

theorem sum_div_eq_degree_dv (e : Fin d →₀ ℕ) : ∑ i, e i / t = (dv t e).degree := by
  rw [Finsupp.degree_eq_sum]; rfl

theorem norm_p_ne : ‖(p : Ql p)‖ ≠ 0 := by
  rw [norm_ne_zero_iff]; exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem exponentDiv_add_smul (ht : 0 < t) (r q : Fin d →₀ ℕ) (hr : ∀ i, r i < t) : dv t (r + t • q) = q := by
  ext i
  simp only [exponentDiv_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt (hr i), zero_add]

theorem range_psi (ht : 0 < t) (f : MvPowerSeries (Fin d) E) : f ∈ (psi E t ht).range ↔
    ∀ a : Fin d →₀ ℕ, ‖((coeff a f : E) : Ql p)‖ * ‖(p : Ql p)‖ ^ (∑ i, a i / t) ≤ 1 := by
  classical
  constructor
  · rintro ⟨g, rfl⟩ a
    rw [coeff_psi', sum_div_eq_degree_dv]
    have : (((toE E (RescaledSubstCoeff E t g a) * ((p : E)⁻¹) ^ (dv t a).degree : E)) : Ql p) =
        (RescaledSubstCoeff E t g a : Ql p) * ((p : Ql p)⁻¹) ^ (dv t a).degree := by
      push_cast; rfl
    rw [this, norm_mul, norm_pow, norm_inv, mul_assoc, ← mul_pow, inv_mul_cancel₀ (norm_p_ne),
      one_pow, mul_one]
    exact nle _
  · intro hf
    let lo : (Fin d ⊕ Fin d →₀ ℕ) → (Fin d →₀ ℕ) := fun D => D.comapDomain Sum.inl Sum.inl_injective.injOn
    let hi : (Fin d ⊕ Fin d →₀ ℕ) → (Fin d →₀ ℕ) := fun D => D.comapDomain Sum.inr Sum.inr_injective.injOn
    have hmem : ∀ D, (∀ i, lo D i < t) →
        (((coeff (lo D + t • hi D) f : E) * (p : E) ^ (hi D).degree : E) : Ql p) ∈ OE E := fun D hD => by
      refine mem_coefficientRing_iff.2 ⟨SetLike.coe_mem _, ?_⟩
      have h1 := hf (lo D + t • hi D)
      rw [sum_div_eq_degree_dv, exponentDiv_add_smul t ht _ _ hD] at h1
      push_cast
      rw [norm_mul, norm_pow]
      exact h1
    let g : MvPowerSeries (Fin d ⊕ Fin d) (OE E) := fun D =>
      if h : ∀ i, lo D i < t then ⟨_, hmem D h⟩ else 0
    refine ⟨g, ?_⟩
    refine MvPowerSeries.ext fun e => ?_
    rw [coeff_psi, Finset.sum_eq_single (dv t e)]
    · have hlt : ∀ i, lo ((e - t • dv t e).sumElim (dv t e)) i < t := fun i => by
        simp only [lo, Finsupp.comapDomain_inl_sumElim, Finsupp.tsub_apply, Finsupp.smul_apply,
          smul_eq_mul, exponentDiv_apply]
        rw [← Nat.mod_eq_sub_mul_div]
        exact Nat.mod_lt _ ht
      change toE E (g _) * _ = _
      simp only [g, dif_pos hlt]
      have hle : t • dv t e ≤ e := (le_exponentDiv_iff t ht).1 le_rfl
      simp only [lo, hi, Finsupp.comapDomain_inl_sumElim, Finsupp.comapDomain_inr_sumElim,
        tsub_add_cancel_of_le hle]
      change (coeff e f * (p : E) ^ (dv t e).degree) * _ = _
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (p_ne E), one_pow, mul_one]
    · intro q hq hne
      have hlt : ¬ ∀ i, lo ((e - t • q).sumElim q) i < t := fun h => by
        apply hne
        refine le_antisymm (Finset.mem_Iic.1 hq) fun i => ?_
        have h1 := h i
        simp only [lo, Finsupp.comapDomain_inl_sumElim, Finsupp.tsub_apply, Finsupp.smul_apply,
          smul_eq_mul] at h1
        rw [exponentDiv_apply]
        have h2 : e i < (q i + 1) * t := by rw [add_mul, one_mul, mul_comm]; omega
        exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ht).2 h2)
      change toE E (g _) * _ = _
      simp only [g, dif_neg hlt, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_Iic.2 le_rfl) h

end ArtinGaloisProofs.PointPowerSeriesRing
