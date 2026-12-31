import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.SenOperatorForm.LinearTerm

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

open scoped MvPowerSeries.WithPiTopology

theorem mulPPullback_zero {R : Type*} [CommRing R] {h : ℕ} :
    mulPPullback p R (0 : MvPowerSeries (Fin h) R) = 0 := by
  simpa using (mulPPullback_C (p := p) (R := R) (h := h) 0)

theorem mulPPullback_one {R : Type*} [CommRing R] {h : ℕ} :
    mulPPullback p R (1 : MvPowerSeries (Fin h) R) = 1 := by
  simpa using (mulPPullback_C (p := p) (R := R) (h := h) 1)

theorem pderiv_a {R : Type*} [CommRing R] {h : ℕ} (k s : Fin h) :
    pderiv (R := R) k ((1 + X s) ^ p - 1 : MvPowerSeries (Fin h) R) =
      if k = s then C (p : R) * (1 + X k) ^ (p - 1) else 0 := by
  classical
  rw [map_sub, pderiv_one, sub_zero, pderiv_pow, map_add, pderiv_one, zero_add, pderiv_X]
  by_cases hks : k = s
  · subst hks
    simp [map_natCast]
  · rw [Pi.single_eq_of_ne (Ne.symm hks), if_neg hks]
    simp

theorem continuous_mvPowerSeries_pderiv {R : Type*} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
    {h : ℕ} (k : Fin h) :
    Continuous (pderiv (R := R) k : MvPowerSeries (Fin h) R → MvPowerSeries (Fin h) R) := by
  refine continuous_pi fun n => ?_
  have : (fun f : MvPowerSeries (Fin h) R => (pderiv (R := R) k f) n) =
      fun f => f (n + Finsupp.single k 1) * ((n k : R) + 1) := by
    funext f
    exact coeff_pderiv f n
  rw [this]
  exact (continuous_apply _).mul continuous_const

theorem pderiv_mulPPullback_chain_rule {R : Type*} [CommRing R] {h : ℕ} (k : Fin h) (f : MvPowerSeries (Fin h) R) :
    pderiv (R := R) k (mulPPullback p R f) =
      C (p : R) * (1 + X k) ^ (p - 1) * mulPPullback p R (pderiv (R := R) k f) := by
  classical
  let _ : UniformSpace R := ⊥
  have _ : DiscreteUniformity R := ⟨rfl⟩
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hc : Continuous (mulPPullback p R : MvPowerSeries (Fin h) R → MvPowerSeries (Fin h) R) :=
    continuous_subst (hasSubst_one_add_X_pow_sub_one p R h)
  have hL : Continuous fun f : MvPowerSeries (Fin h) R => pderiv (R := R) k (mulPPullback p R f) :=
    (continuous_mvPowerSeries_pderiv k).comp hc
  have hR : Continuous fun f : MvPowerSeries (Fin h) R =>
      C (p : R) * (1 + X k) ^ (p - 1) * mulPPullback p R (pderiv (R := R) k f) :=
    continuous_const.mul (hc.comp (continuous_mvPowerSeries_pderiv k))
  have hpoly : ∀ P : MvPolynomial (Fin h) R,
      pderiv (R := R) k (mulPPullback p R (P : MvPowerSeries (Fin h) R)) =
        C (p : R) * (1 + X k) ^ (p - 1) * mulPPullback p R (pderiv (R := R) k (P : MvPowerSeries (Fin h) R)) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.coe_C, mulPPullback_C, pderiv_C, mulPPullback_zero, mul_zero]
    | add P Q hP hQ =>
      rw [MvPolynomial.coe_add, mulPPullback_add, map_add, hP, hQ, map_add, mulPPullback_add]
      ring
    | mul_X P s hP =>
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, mulPPullback_mul, Derivation.leibniz,
        Derivation.leibniz, hP, mulPPullback_add]
      simp only [smul_eq_mul, mulPPullback_mul]
      have hX : mulPPullback p R (X s : MvPowerSeries (Fin h) R) = (1 + X s) ^ p - 1 := by
        unfold mulPPullback
        rw [subst_X (hasSubst_one_add_X_pow_sub_one p R h)]
      rw [hX, pderiv_a, pderiv_X]
      by_cases hks : k = s
      · subst hks
        simp only [if_pos, Pi.single_eq_same, mulPPullback_one]
        ring
      · rw [if_neg hks, Pi.single_eq_of_ne (Ne.symm hks)]
        rw [mulPPullback_zero]
        ring
  have := Continuous.ext_on (MvPowerSeries.WithPiTopology.denseRange_toMvPowerSeries) hL hR
    (by rintro _ ⟨P, rfl⟩; exact hpoly P)
  exact congrFun this f

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
