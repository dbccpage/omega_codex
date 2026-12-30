import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ScalarModule

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

def binomialSubstSeries (a : Fin R → Fin h → ℤ_[p]) (r : Fin R) : padicIntMvPowerSeries p h := th p (a r) - 1

theorem constantCoeff_binomialMonomial (a : Fin h → ℤ_[p]) : constantCoeff (th p a) = 1 := by
  rw [th, map_prod]
  exact Finset.prod_eq_one fun j _ => constantCoeff_padicBinomialPow_eq_one j (a j)

theorem T_hasSubst (a : Fin R → Fin h → ℤ_[p]) : HasSubst (binomialSubstSeries a) :=
  hasSubst_of_constantCoeff_zero fun r => by rw [binomialSubstSeries, map_sub, constantCoeff_binomialMonomial, map_one, sub_self]

def binomialSubstRingHom (a : Fin R → Fin h → ℤ_[p]) : padicIntMvPowerSeries p R →+* padicIntMvPowerSeries p h :=
  (substAlgHom (R := ℤ_[p]) (T_hasSubst a)).toRingHom

theorem binomialSubstRingHom_apply (a : Fin R → Fin h → ℤ_[p]) (f : padicIntMvPowerSeries p R) :
    binomialSubstRingHom a f = subst (binomialSubstSeries a) f :=
  congrFun (coe_substAlgHom (T_hasSubst a)) f

theorem binomialSubstRingHom_X (a : Fin R → Fin h → ℤ_[p]) (r : Fin R) : binomialSubstRingHom a (X r) = binomialSubstSeries a r := by
  rw [binomialSubstRingHom_apply, subst_X (T_hasSubst a)]

theorem binomialSubstRingHom_mem_pow (a : Fin R → Fin h → ℤ_[p]) (k : ℕ) {f : padicIntMvPowerSeries p R} (hf : f ∈ padicSeriesMaximalIdeal p R ^ k) :
    binomialSubstRingHom a f ∈ padicSeriesMaximalIdeal p h ^ k := by
  have hmap : Ideal.map (binomialSubstRingHom a) (padicSeriesMaximalIdeal p R) ≤ padicSeriesMaximalIdeal p h := by
    rw [padicSeriesMaximalIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with rfl | ⟨i, rfl⟩
    · have : binomialSubstRingHom a (C (p : ℤ_[p])) = C (p : ℤ_[p]) := by
        rw [binomialSubstRingHom_apply, subst_C]
      rw [this]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [binomialSubstRingHom_X]
      exact mem_maximalIdeal_of_constantCoeff_eq_zero p (by rw [binomialSubstSeries, map_sub, constantCoeff_binomialMonomial, map_one, sub_self])
  have h1 : binomialSubstRingHom a f ∈ Ideal.map (binomialSubstRingHom a) (padicSeriesMaximalIdeal p R ^ k) := Ideal.mem_map_of_mem _ hf
  rw [Ideal.map_pow] at h1
  exact Ideal.pow_right_mono hmap k h1

theorem th_nsmul (a : Fin h → ℤ_[p]) (n : ℕ) : th p a ^ n = th p ((n : ℤ_[p]) • a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_smul, binomialMonomial_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← binomialMonomial_add, Nat.cast_succ, add_smul, one_smul]

theorem substitution_onePlusXPow_eq_th_smul (a : Fin R → Fin h → ℤ_[p]) (r : Fin R) (c : ℤ_[p]) :
    binomialSubstRingHom a (onePlusXPadicPow p r c) = th p (c • a r) := by
  refine eq_of_forall_sub_mem_maximalIdeal_pow p fun k => ?_
  rw [← Ideal.Quotient.eq]
  have hn : (p : ℤ_[p]) ^ k ∣ c - ((PadicInt.toZModPow k c).val : ℕ) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      map_natCast, ZMod.natCast_zmod_val, sub_self]
  have e1 : Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (binomialSubstRingHom a (onePlusXPadicPow p r c)) =
      Ideal.Quotient.mk _ (binomialSubstRingHom a (onePlusXPadicPow p r ((PadicInt.toZModPow k c).val : ℕ))) := by
    rw [Ideal.Quotient.eq, ← map_sub]
    exact binomialSubstRingHom_mem_pow a k (binomialPower_sub_mem_pow_of_dvd_sub p r k hn)
  rw [e1, binomialPower_natCast, map_pow, map_add, map_one, binomialSubstRingHom_X, binomialSubstSeries,
    show (1 : padicIntMvPowerSeries p h) + (th p (a r) - 1) = th p (a r) by ring, th_nsmul, mk_binomialMonomial,
    mk_binomialMonomial]
  congr 1
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_natCast, ZMod.natCast_zmod_val]

theorem binomialMonomial_sum {ι : Type} (s : Finset ι) (x : ι → Fin h → ℤ_[p]) :
    th p (∑ i ∈ s, x i) = ∏ i ∈ s, th p (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [binomialMonomial_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, binomialMonomial_add, ih]

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
