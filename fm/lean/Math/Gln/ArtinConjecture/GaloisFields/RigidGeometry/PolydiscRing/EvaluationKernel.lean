import Gln.ArtinConjecture.GaloisFields.RigidGeometry.PolydiscRing.ReductionOfMonomials
set_option autoImplicit false
noncomputable section
open LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing MvPowerSeries

namespace ArtinGaloisProofs.PointPowerSeriesRing
variable {p : ℕ} [Fact p.Prime] (E : Cf p) {d : ℕ} (t : ℕ)

section
variable (x w : Fin d → OE E) (f : MvPowerSeries (Fin d ⊕ Fin d) (OE E) →+* OE E)
  (hC : ∀ a, f (C a) = a) (hX : ∀ s, f (X s) = Sum.elim x w s)
include hC hX

theorem ev_monomial (D : Fin d ⊕ Fin d →₀ ℕ) (c : OE E) :
    f (monomial D c) = c * ((∏ i, x i ^ lo D i) * ∏ i, w i ^ hi D i) := by
  rw [MvPowerSeries.monomial_eq', map_mul, hC, map_finsuppProd]
  simp only [map_pow, hX]
  rw [Finsupp.prod_fintype _ _ (fun s => pow_zero _), Fintype.prod_sum_type]
  rfl

variable (hxw : ∀ i, x i ^ t = p * w i)
include hxw

theorem ev_red_monomial (ht : 0 < t) (D : Fin d ⊕ Fin d →₀ ℕ) (c : OE E) :
    f (red E t (monomial D c)) = f (monomial D c) := by
  rw [red_monomial E t ht, ev_monomial E x w f hC hX, ev_monomial E x w f hC hX]
  simp only [lo_sumElim, hi_sumElim]
  rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [md_apply_eq_mod, exponentDiv_apply, Finsupp.add_apply]
  conv_rhs => rw [← Nat.mod_add_div (lo D i) t]
  rw [pow_add (x i), pow_mul, hxw, mul_pow]
  ring

theorem ev_red (ht : 0 < t) (P : MvPolynomial (Fin d ⊕ Fin d) (OE E)) :
    f (red E t (P : MvPowerSeries (Fin d ⊕ Fin d) (OE E))) = f P := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [MvPolynomial.coe_monomial]
    exact ev_red_monomial E t x w f hC hX hxw ht u a
  | add P Q hP hQ => rw [MvPolynomial.coe_add, red_add, map_add, map_add, hP, hQ]
end

theorem ev_ker (ht : 0 < t) (x w : Fin d → OE E)
    (f : MvPowerSeries (Fin d ⊕ Fin d) (OE E) →+* OE E) (hC : ∀ a, f (C a) = a)
    (hX : ∀ s, f (X s) = Sum.elim x w s) (hxw : ∀ i, x i ^ t = p * w i)
    (hm : ∀ M g, g ∈ maximalIdeal (MvPowerSeries (Fin d ⊕ Fin d) (OE E)) ^ M → f g ∈ maximalIdeal (OE E) ^ M)
    [IsHausdorff (maximalIdeal (OE E)) (OE E)]
    (g : MvPowerSeries (Fin d ⊕ Fin d) (OE E)) (hg : psi E t ht g = 0) : f g = 0 := by
  refine haus_eq (I := maximalIdeal (OE E)) fun M => ?_
  have hu : g - algebraMap (MvPolynomial _ (OE E)) _ (truncTotal (t * M) g) ∈ xx _ _ ^ (t * M) := tail g (t * M)
  have hred := red_small E t ht M (mem_xx'.1 hu)
  have hu2 : g - algebraMap (MvPolynomial _ (OE E)) _ (truncTotal (t * M) g) ∈
      maximalIdeal (MvPowerSeries (Fin d ⊕ Fin d) (OE E)) ^ M :=
    Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left M ht) (Ideal.pow_right_mono variableIdeal_le_maximalIdeal _ hu)
  have e1 := ev_red E t x w f hC hX hxw ht (truncTotal (t * M) g)
  have e2 := red_sub E t g (algebraMap (MvPolynomial _ (OE E)) _ (truncTotal (t * M) g))
  rw [red_eq_zero E t ht hg, zero_sub] at e2
  rw [alg_eq] at e2 hu2 hred
  have key : f g = f (g - (truncTotal (t * M) g : MvPowerSeries (Fin d ⊕ Fin d) (OE E))) -
      f (red E t (g - (truncTotal (t * M) g : MvPowerSeries (Fin d ⊕ Fin d) (OE E)))) := by
    rw [e2, map_neg, sub_neg_eq_add, map_sub, e1]; ring
  rw [sub_zero, key]
  exact sub_mem (hm M _ hu2) (hm M _ hred)

end ArtinGaloisProofs.PointPowerSeriesRing
