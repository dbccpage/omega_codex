import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.ShearAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.MonomialSubstitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.RegularitySubstitution

namespace AbsoluteGrothendieck.WeightTowerSplitting.Fact
open MvPowerSeries AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.DeterminantFactorization

variable {p : ℕ} [hp : Fact p.Prime]

instance instCharPMvPowerSeriesZMod : CharP (MvPowerSeries (Fin 1) (ZMod p)) p :=
  charP_of_injective_algebraMap (R := ZMod p) (MvPowerSeries.C_injective) p

theorem frobenius_one_add_X_pow_sub_one (k : ℕ) : ((1 : MvPowerSeries (Fin 1) (ZMod p)) + X 0) ^ (p ^ k) - 1 = X 0 ^ (p ^ k) := by
  rw [add_pow_char_pow, one_pow, add_sub_cancel_left]

theorem rho_push {h : ℕ} (N : ℕ) (f : padicIntMvPowerSeries p (h + 1)) :
    subst (firstVariableSubst (ZMod p) h) (map (PadicInt.toZMod (p := p)) (push p (shearMatrix₂ p h N) f)) =
      subst (fun i : Fin (h + 1) => (X 0 : MvPowerSeries (Fin 1) (ZMod p)) ^ (p ^ (N * i.val)))
        (map (PadicInt.toZMod (p := p)) f) := by
  have hGR := (AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.groupElementLinearTermRules_holds (p := p)) (h + 1)
  have ha : HasSubst (fun i => grp p (shearMatrix₂ p h N i) - 1) :=
    hasSubst_of_constantCoeff_zero fun i => by rw [map_sub, (hGR.2.2.1 _).1, map_one, sub_self]
  have hb := b_hasSubst (ZMod p) h
  show subst (firstVariableSubst (ZMod p) h) (map (PadicInt.toZMod (p := p))
    (subst (fun i => grp p (shearMatrix₂ p h N i) - 1) f)) = _
  rw [map_subst ha, subst_comp_subst_apply (ha.map _) hb]
  congr 1
  funext i
  rw [grp_row, ← coe_substAlgHom hb]
  by_cases hi : i = 0
  · subst hi
    simp [subst_X hb, firstVariableSubst]
  · rw [if_neg hi]
    simp only [map_sub, map_mul, map_add, map_one, map_pow, map_X, substAlgHom_X, firstVariableSubst, if_neg hi,
      add_zero, one_mul]
    exact frobenius_one_add_X_pow_sub_one _

theorem exists_not_dvd_coeff_push_shearMatrix {h : ℕ} {f : padicIntMvPowerSeries p (h + 1)} (hf : ¬ (p : padicIntMvPowerSeries p (h + 1)) ∣ f) :
    ∃ N d : ℕ, ¬ (p : ℤ_[p]) ∣ coeff (Finsupp.single 0 d) (push p (shearMatrix₂ p h N) f) := by
  classical
  set G := map (PadicInt.toZMod (p := p)) f with hGdef
  have hG : G ≠ 0 := fun h0 => hf ((map_p_eq f).mp h0)
  obtain ⟨D, hD⟩ := weight_subst (σ := (Fin (h + 1))ᵒᵈ) (K := ZMod p) (G := G) hG
  have hp2 : 2 ≤ p := hp.out.two_le
  have hw := hD (fun i => p ^ ((D + 1) * (OrderDual.ofDual i).val))
    (fun i => pow_pos (by omega) _) (by
      intro i j hij
      have hij' : (OrderDual.ofDual j).val < (OrderDual.ofDual i).val := hij
      have h1 : D + 1 ≤ p ^ (D + 1) := (Nat.lt_pow_self (by omega)).le
      calc p ^ ((D + 1) * (OrderDual.ofDual j).val) * (D + 1)
          ≤ p ^ ((D + 1) * (OrderDual.ofDual j).val) * p ^ (D + 1) := Nat.mul_le_mul_left _ h1
        _ = p ^ ((D + 1) * ((OrderDual.ofDual j).val + 1)) := by rw [← pow_add]; ring_nf
        _ ≤ p ^ ((D + 1) * (OrderDual.ofDual i).val) :=
            Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega)))
  refine ⟨D + 1, ?_⟩
  have key := rho_push (p := p) (h := h) (D + 1) f
  have hne : subst (firstVariableSubst (ZMod p) h) (map (PadicInt.toZMod (p := p)) (push p (shearMatrix₂ p h (D + 1)) f)) ≠ 0 := by
    rw [key]; exact hw
  obtain ⟨e, he⟩ : ∃ e, coeff e (subst (firstVariableSubst (ZMod p) h)
      (map (PadicInt.toZMod (p := p)) (push p (shearMatrix₂ p h (D + 1)) f))) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (MvPowerSeries.ext fun e => by rw [hc e, map_zero])
  rw [coeff_rho, coeff_map] at he
  exact ⟨e 0, fun hd => he (toZMod_eq_zero_iff_dvd.mpr hd)⟩

end AbsoluteGrothendieck.WeightTowerSplitting.Fact
