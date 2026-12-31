import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.LogarithmStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TaylorSeries.LogBinomialSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Hasse.BinomialPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.MultiplicativeFormalGroup.Basic

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem mvPowerSeries_map_pderiv₂ {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {h : ℕ}
    (i : Fin h) (f : MvPowerSeries (Fin h) R) :
    MvPowerSeries.map φ (pderiv (R := R) i f) = pderiv (R := S) i (MvPowerSeries.map φ f) := by
  ext n
  simp only [coeff_pderiv, coeff_map, map_mul, map_add, map_natCast, map_one]

theorem hasSubst_const_X₃ {h : ℕ} (m : Fin h) :
    HasSubst (fun _ : Fin 1 => (X m : MvPowerSeries (Fin h) ℂ_[p])) :=
  hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X m

theorem logOneAddX_eq_subst_mulFormalLog {h : ℕ} (m : Fin h) :
    logOneAddXPadicComplex p m = subst (fun _ : Fin 1 => (X m : MvPowerSeries (Fin h) ℂ_[p]))
      (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG.mulFormalLog (Cp := ℂ_[p])) := by
  ext e
  rw [AbsoluteGrothendieck.MultivariableSenOperator.Leaf.coeff_substX, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG.mulFormalLog_coeff_single]
  show (if e = Finsupp.single m (e m) ∧ 0 < e m then
    (-1 : ℂ_[p]) ^ (e m + 1) / (e m : ℂ_[p]) else 0) = _
  by_cases h1 : e = Finsupp.single m (e m)
  · rw [if_pos h1]
    by_cases h2 : e m = 0
    · rw [if_neg (fun h => by omega), if_pos h2]
    · rw [if_pos ⟨h1, Nat.pos_of_ne_zero h2⟩, if_neg h2]
  · rw [if_neg (fun h => h1 h.1), if_neg h1]

theorem constantCoeff_logOneAddX {h : ℕ} (m : Fin h) : constantCoeff (logOneAddXPadicComplex p m) = 0 := by
  rw [logOneAddX_eq_subst_mulFormalLog]
  exact constantCoeff_subst_eq_zero (hasSubst_const_X₃ p m) (fun _ => constantCoeff_X m)
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG.mulFormalLog_const

theorem pderiv_logOneAddX {h : ℕ} (m i : Fin h) :
    pderiv (R := ℂ_[p]) i (logOneAddXPadicComplex p m) =
      subst (fun _ : Fin 1 => (X m : MvPowerSeries (Fin h) ℂ_[p]))
        (pderiv (R := ℂ_[p]) 0 (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG.mulFormalLog (Cp := ℂ_[p]))) *
        pderiv (R := ℂ_[p]) i (X m : MvPowerSeries (Fin h) ℂ_[p]) := by
  rw [logOneAddX_eq_subst_mulFormalLog, AbsoluteGrothendieck.MultivariableSenOperator.Leaf.restriction_chain (hasSubst_const_X₃ p m) (fun _ => constantCoeff_X m),
    Fin.sum_univ_one]

theorem pderiv_logOneAddX_of_ne {h : ℕ} (m i : Fin h) (hi : i ≠ m) : pderiv (R := ℂ_[p]) i (logOneAddXPadicComplex p m) = 0 := by
  rw [pderiv_logOneAddX, pderiv_X_of_ne (Ne.symm hi), mul_zero]

theorem one_add_X_mul_pderiv_logOneAddX_self {h : ℕ} (m : Fin h) :
    (1 + X m) * pderiv (R := ℂ_[p]) m (logOneAddXPadicComplex p m) = 1 := by
  have ha := hasSubst_const_X₃ p m
  rw [pderiv_logOneAddX, pderiv_X_self, mul_one]
  have hd := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG.mulInvariantDerivation_log (Cp := ℂ_[p])
  rw [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG.mulInvariantDerivation_apply] at hd
  have h2 := congrArg (subst (fun _ : Fin 1 => (X m : MvPowerSeries (Fin h) ℂ_[p]))) hd
  rw [subst_mul ha, subst_add ha, subst_X ha, mvPowerSeries_subst_one ha] at h2
  exact h2

theorem subst_logOneAddX_eq_sum : logOneAddXSubst p := by
  intro h a σ m
  set ι := (rankOneBaseCp p).ι with hι
  set b : Fin h → MvPowerSeries (Fin h) ℂ_[p] :=
    fun k => MvPowerSeries.map ι (galoisSubstSeries p a σ k) with hbdef
  have hb0 : ∀ k, constantCoeff (b k) = 0 := by
    intro k
    rw [hbdef, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      galoisSubstSeries_const, map_zero]
  have hb : HasSubst b := hasSubst_of_constantCoeff_zero hb0
  set G : MvPowerSeries (Fin h) ℂ_[p] := MvPowerSeries.map ι (∏ j, onePlusXPadicPow p j (a σ m j)) with hGdef
  have hbm : b m = G - 1 := by
    show MvPowerSeries.map ι ((∏ j, onePlusXPadicPow p j (a σ m j)) - 1) = _
    rw [map_sub, map_one]
  have hG : ∀ k, (1 + X k) * pderiv (R := ℂ_[p]) k G = C (ι (a σ m k)) * G := by
    intro k
    have := congrArg (MvPowerSeries.map ι) (AbsoluteGrothendieck.PolydiscTaylorSeries.Gd.log_dprod (p := p) (a σ m) k)
    rw [map_mul, map_mul, map_add, map_one, map_X, map_C, mvPowerSeries_map_pderiv₂] at this
    exact this
  have hS : G * subst b (pderiv (R := ℂ_[p]) m (logOneAddXPadicComplex p m)) = 1 := by
    have := congrArg (subst b) (one_add_X_mul_pderiv_logOneAddX_self p m)
    rw [subst_mul hb, subst_add hb, subst_X hb, mvPowerSeries_subst_one hb, hbm] at this
    rwa [add_sub_cancel] at this
  apply pderiv.ext
  · intro k
    have hu : IsUnit (1 + X k : MvPowerSeries (Fin h) ℂ_[p]) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff]
      simp
    apply hu.mul_left_cancel
    have eL : (1 + X k) * pderiv (R := ℂ_[p]) k (subst b (logOneAddXPadicComplex p m)) = C (ι (a σ m k)) := by
      rw [AbsoluteGrothendieck.MultivariableSenOperator.Leaf.restriction_chain hb hb0, Finset.mul_sum, Finset.sum_eq_single m]
      · rw [hbm, map_sub, Derivation.map_one_eq_zero, sub_zero, mul_left_comm, hG k,
          mul_left_comm, mul_comm _ G, hS, mul_one]
      · intro i _ hi
        rw [pderiv_logOneAddX_of_ne p m i hi, ← coe_substAlgHom hb, map_zero, zero_mul, mul_zero]
      · intro hm
        exact absurd (Finset.mem_univ m) hm
    have eR : (1 + X k) * pderiv (R := ℂ_[p]) k (∑ j, C (ι (a σ m j)) * logOneAddXPadicComplex p j) =
        C (ι (a σ m k)) := by
      rw [map_sum, Finset.mul_sum, Finset.sum_eq_single k]
      · rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, mul_left_comm,
          one_add_X_mul_pderiv_logOneAddX_self, mul_one]
      · intro j _ hj
        rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul,
          pderiv_logOneAddX_of_ne p j k (Ne.symm hj), mul_zero, mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [eL, eR]
  · rw [constantCoeff_subst_eq_zero hb hb0 (constantCoeff_logOneAddX p m), map_sum]
    simp [constantCoeff_logOneAddX]

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
