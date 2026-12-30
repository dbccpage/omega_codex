import Gln.ArtinConjecture.GaloisFields.RigidGeometry.PolydiscRing.Points
set_option autoImplicit false
noncomputable section
open LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing MvPowerSeries

namespace ArtinGaloisProofs.PointPowerSeriesRing
variable {p : ℕ} [Fact p.Prime] (E : Cf p) {d : ℕ} (t : ℕ)

section
variable {S : Type} [CommRing S] [Algebra (OE E) S] (x w : Fin d → S)
  (f : MvPowerSeries (Fin d ⊕ Fin d) (OE E) →+* S)
  (hC : ∀ a, f (C a) = algebraMap (OE E) S a) (hX : ∀ s, f (X s) = Sum.elim x w s)
include hC hX

theorem eval_monomial_sum_vars (D : Fin d ⊕ Fin d →₀ ℕ) (c : OE E) :
    f (monomial D c) = algebraMap (OE E) S c * ((∏ i, x i ^ lo D i) * ∏ i, w i ^ hi D i) := by
  rw [MvPowerSeries.monomial_eq', map_mul, hC, map_finsuppProd]
  simp only [map_pow, hX]
  rw [Finsupp.prod_fintype _ _ (fun s => pow_zero _), Fintype.prod_sum_type]
  rfl

variable (hxw : ∀ i, x i ^ t = (p : S) * w i)
include hxw

theorem eval_reduce_monomial (ht : 0 < t) (D : Fin d ⊕ Fin d →₀ ℕ) (c : OE E) :
    f (red E t (monomial D c)) = f (monomial D c) := by
  rw [red_monomial E t ht, eval_monomial_sum_vars E x w f hC hX, eval_monomial_sum_vars E x w f hC hX]
  simp only [lo_sumElim, hi_sumElim, map_mul, map_pow, map_natCast]
  rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  simp only [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [md_apply_eq_mod, exponentDiv_apply, Finsupp.add_apply]
  conv_rhs => rw [← Nat.mod_add_div (lo D i) t]
  rw [pow_add (x i), pow_mul, hxw, mul_pow]
  ring

theorem eval_reduce_polynomial (ht : 0 < t) (P : MvPolynomial (Fin d ⊕ Fin d) (OE E)) :
    f (red E t (P : MvPowerSeries (Fin d ⊕ Fin d) (OE E))) = f P := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [MvPolynomial.coe_monomial]
    exact eval_reduce_monomial E t x w f hC hX hxw ht u a
  | add P Q hP hQ => rw [MvPolynomial.coe_add, red_add, map_add, map_add, hP, hQ]
end

def PolydiscRelationIdeal : Ideal (MvPowerSeries (Fin d ⊕ Fin d) (OE E)) :=
  Ideal.span (Set.range fun i : Fin d => X (Sum.inl i) ^ t - (p : MvPowerSeries (Fin d ⊕ Fin d) (OE E)) * X (Sum.inr i))

theorem ker_le_polydiscRelationIdeal (fd : FiniteDimensional ℚ_[p] E) (ht : 0 < t) {g : MvPowerSeries (Fin d ⊕ Fin d) (OE E)}
    (hg : psi E t ht g = 0) : g ∈ PolydiscRelationIdeal E t := by
  have := noethO fd
  let I := PolydiscRelationIdeal E t (d := d)
  let f := Ideal.Quotient.mk I
  have hC : ∀ a, f (C a) = algebraMap (OE E) _ a := fun a => rfl
  have hX : ∀ s, f (X s) = Sum.elim (fun i => f (X (Sum.inl i))) (fun i => f (X (Sum.inr i))) s := by
    intro s; cases s <;> rfl
  have hxw : ∀ i, f (X (Sum.inl i)) ^ t = (p : MvPowerSeries (Fin d ⊕ Fin d) (OE E) ⧸ I) * f (X (Sum.inr i)) := by
    intro i
    rw [← map_pow, ← map_natCast f, ← map_mul, Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨i, rfl⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hH : IsHausdorff (maximalIdeal (MvPowerSeries (Fin d ⊕ Fin d) (OE E)))
    (MvPowerSeries (Fin d ⊕ Fin d) (OE E) ⧸ I) := inferInstance
  refine hH.haus _ fun M => ?_
  rw [SModEq.zero]
  have hu : g - algebraMap (MvPolynomial _ (OE E)) _ (truncTotal (t * M) g) ∈ xx _ _ ^ (t * M) := tail g (t * M)
  have hred := red_small E t ht M (mem_xx'.1 hu)
  have hu2 : g - algebraMap (MvPolynomial _ (OE E)) _ (truncTotal (t * M) g) ∈
      maximalIdeal (MvPowerSeries (Fin d ⊕ Fin d) (OE E)) ^ M :=
    Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left M ht) (Ideal.pow_right_mono variableIdeal_le_maximalIdeal _ hu)
  have e1 := eval_reduce_polynomial E t _ _ f hC hX hxw ht (truncTotal (t * M) g)
  have e2 := red_sub E t g (algebraMap (MvPolynomial _ (OE E)) _ (truncTotal (t * M) g))
  rw [red_eq_zero E t ht hg, zero_sub] at e2
  rw [alg_eq] at e2 hu2 hred
  have key : f g = f (g - (truncTotal (t * M) g : MvPowerSeries (Fin d ⊕ Fin d) (OE E))) -
      f (red E t (g - (truncTotal (t * M) g : MvPowerSeries (Fin d ⊕ Fin d) (OE E)))) := by
    rw [e2, map_neg, sub_neg_eq_add, map_sub, e1]; ring
  have hmem : ∀ v ∈ maximalIdeal (MvPowerSeries (Fin d ⊕ Fin d) (OE E)) ^ M,
      f v ∈ (maximalIdeal (MvPowerSeries (Fin d ⊕ Fin d) (OE E)) ^ M • ⊤ :
        Submodule (MvPowerSeries (Fin d ⊕ Fin d) (OE E)) (MvPowerSeries (Fin d ⊕ Fin d) (OE E) ⧸ I)) :=
    fun v hv => by
      have : f v = v • (1 : MvPowerSeries (Fin d ⊕ Fin d) (OE E) ⧸ I) := by
        calc f v = Ideal.Quotient.mk I (v • 1) := by rw [smul_eq_mul, mul_one]
          _ = v • Ideal.Quotient.mk I 1 := by
            rw [← Ideal.Quotient.mk_eq_mk, Submodule.Quotient.mk_smul, Ideal.Quotient.mk_eq_mk]
          _ = v • 1 := by rw [map_one]
      rw [this]; exact Submodule.smul_mem_smul hv trivial
  rw [key]
  exact sub_mem (hmem _ hu2) (hmem _ hred)

end ArtinGaloisProofs.PointPowerSeriesRing
