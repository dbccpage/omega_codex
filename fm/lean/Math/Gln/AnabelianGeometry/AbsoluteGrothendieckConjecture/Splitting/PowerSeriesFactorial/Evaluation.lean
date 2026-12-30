import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.EvaluationRules
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.ShearAutomorphisms

namespace AbsoluteGrothendieck.WeightTowerSplitting.Fact
open MvPowerSeries AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.DeterminantFactorization

theorem succ_rename {R : Type*} [CommRing R] {n : ℕ} (D : MvPowerSeries (Fin n) R) :
    finSuccEquiv R n (rename (Fin.succEmb n) D) = PowerSeries.C D := by
  ext k x
  rw [coeff_coeff_finSuccEquiv, PowerSeries.coeff_C]
  split_ifs with hk
  · subst hk
    have : x.cons 0 = Finsupp.embDomain (Fin.succEmb n) x := by
      ext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rw [Finsupp.cons_zero, Finsupp.embDomain_of_notMem_range]
        rintro ⟨j, hj⟩
        exact Fin.succ_ne_zero j hj
      · rw [Finsupp.cons_succ]
        exact (Finsupp.embDomain_apply_self (Fin.succEmb n) x j).symm
    rw [this, coeff_embDomain_rename]
  · rw [map_zero]
    apply coeff_rename_eq_zero
    rintro ⟨y, hy⟩
    have := congrArg (fun z => z 0) hy
    simp only [Finsupp.cons_zero] at this
    rw [Finsupp.mapDomain_of_notMem_range] at this
    · exact hk this.symm
    · rintro ⟨j, hj⟩
      exact Fin.succ_ne_zero j hj

variable {p : ℕ} [hp : Fact p.Prime]

theorem ev_grp_single₂ {h k : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : ∀ i, ζ i ^ p ^ k = 1) (i : Fin h) :
    ev p ζ (grp p (Pi.single i 1)) = ζ i := by
  obtain ⟨E, hE, -, hX⟩ := ((IntegralLogarithm₃.groupRingEvaluationRules_holds (p := p) h).2.2 k ζ hζ).1
  rw [(IntegralLogarithm₃.groupElementLinearTermRules_holds (p := p) h).2.2.2.1, ← hE, map_add, map_one, hX]
  ring

theorem ev_finSuccEquiv_symm_C {h k : ℕ} {ζ : Fin (h + 1) → ℂ_[p]} (hζ : ∀ i, ζ i ^ p ^ k = 1) (D : padicIntMvPowerSeries p h) :
    ev p ζ ((finSuccEquiv ℤ_[p] h).symm (PowerSeries.C D)) = ev p (fun i => ζ i.succ) D := by
  let y : Matrix (Fin h) (Fin (h + 1)) ℤ_[p] := fun i => Pi.single i.succ 1
  have h1 : (finSuccEquiv ℤ_[p] h).symm (PowerSeries.C D) = push p y D := by
    rw [← succ_rename, AlgEquiv.symm_apply_apply, rename_eq_subst]
    show _ = subst (fun i : Fin h => grp p (Pi.single i.succ 1) - 1) D
    congr 1
    funext i
    rw [(IntegralLogarithm₃.groupElementLinearTermRules_holds (p := p) (h + 1)).2.2.2.1]
    simp
  rw [h1, ((IntegralLogarithm₃.groupRingEvaluationRules_holds (p := p) (h + 1)).2.2 k ζ hζ).2.2.1 h y D]
  congr 1
  funext i
  exact ev_grp_single₂ hζ i.succ

theorem ev_finSuccEquiv_symm_polynomial {h k : ℕ} {ζ : Fin (h + 1) → ℂ_[p]} (hζ : ∀ i, ζ i ^ p ^ k = 1)
    (E : padicIntMvPowerSeries p h →+* ℂ_[p]) (hE : ∀ f, E f = ev p (fun i => ζ i.succ) f) (W : Polynomial (padicIntMvPowerSeries p h)) :
    ev p ζ ((finSuccEquiv ℤ_[p] h).symm (W : PowerSeries (padicIntMvPowerSeries p h))) = (W.map E).eval (ζ 0 - 1) := by
  obtain ⟨E1, hE1, -, hX⟩ := ((IntegralLogarithm₃.groupRingEvaluationRules_holds (p := p) (h + 1)).2.2 k ζ hζ).1
  have hX0 : (finSuccEquiv ℤ_[p] h).symm PowerSeries.X = X 0 := by
    rw [AlgEquiv.symm_apply_eq, finSuccEquiv_X_zero]
  rw [← hE1]
  induction W using Polynomial.induction_on with
  | C a => rw [Polynomial.coe_C, hE1, ev_finSuccEquiv_symm_C hζ, ← hE]; simp
  | add a b ha hb => rw [Polynomial.coe_add, map_add, map_add, ha, hb]; simp
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, Polynomial.coe_mul, map_mul, map_mul, ih, Polynomial.coe_X, hX0, hX]
    simp [Polynomial.map_mul, Polynomial.eval_mul]

end AbsoluteGrothendieck.WeightTowerSplitting.Fact
