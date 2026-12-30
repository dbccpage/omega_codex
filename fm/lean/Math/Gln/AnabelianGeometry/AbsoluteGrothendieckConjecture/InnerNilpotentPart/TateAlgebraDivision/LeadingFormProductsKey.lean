import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.TateAlgebraDivision.Division
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.TateAlgebraDivision.TaylorSeries

namespace AbsoluteGrothendieck.InnerNilpotentPart.TateAlgebraDivision
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {h k : ℕ}

theorem evalCpPowerSeries_C₂ (z : Fin h → ℂ_[p]) (a : ℂ_[p]) : evalCpPowerSeries p z (MvPowerSeries.C a) = a := by
  classical
  unfold evalCpPowerSeries
  rw [tsum_eq_single 0 fun M hM => by rw [MvPowerSeries.coeff_C, if_neg hM, zero_mul]]
  simp

theorem evalCpPowerSeries_one_add_X_pow {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) (i : Fin h) (n : ℕ) :
    evalCpPowerSeries p z ((1 + MvPowerSeries.X i) ^ n) = (1 + z i) ^ n := by
  have hzn : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hz m)
  induction n with
  | zero => simpa using evalCpPowerSeries_one p z
  | succ n ih =>
    rw [pow_succ, pow_succ, evalCpPowerSeries_mul p hzn (gaussNormLe_pow p (gaussNormLe_one_add_X p i) n).1 (gaussNormLe_one_add_X p i).1, ih,
      evalCpPowerSeries_add p hzn (one_mem _) (gaussNormLe_X p i).1, evalCpPowerSeries_one, evalCpPowerSeries_X]

theorem omega_mem_tateAlgebraEqualRadius (k : ℕ) (i : Fin h) : torsionSeries p k i ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) :=
  sub_mem (gaussNormLe_pow p (gaussNormLe_one_add_X p i) _).1 (one_mem _)

theorem eval_omega_torsionPoint_eq_zero {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) (i : Fin h) : evalCpPowerSeries p z (torsionSeries p k i) = 0 := by
  have hzn : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hz m)
  have h1 := evalCpPowerSeries_add p hzn (omega_mem_tateAlgebraEqualRadius p k i) (one_mem _)
  rw [show torsionSeries p k i + 1 = (1 + MvPowerSeries.X i) ^ (p ^ k) from sub_add_cancel _ _, evalCpPowerSeries_one_add_X_pow p hz, hz i,
    evalCpPowerSeries_one] at h1
  exact right_eq_add.1 h1

theorem u_ev (a : Fin h → ZMod (p ^ k)) : oneAddXMonomial p a ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) ∧
    ∀ z : Fin h → ℂ_[p], isLevelTorsionPoint p k z → evalCpPowerSeries p z (oneAddXMonomial p a) = ∏ m, (1 + z m) ^ (a m).val := by
  refine ⟨prod_mem fun m _ => (gaussNormLe_pow p (gaussNormLe_one_add_X p m) _).1, fun z hz => ?_⟩
  have hzn : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hz m)
  have h1 := map_prod (tateAlgebraEvalHom p hzn)
    (fun m => ⟨(1 + MvPowerSeries.X m) ^ (a m).val, (gaussNormLe_pow p (gaussNormLe_one_add_X p m) _).1⟩) Finset.univ
  simp only [← evalCpPowerSeries_one_add_X_pow p hz]
  refine Eq.trans ?_ h1
  show _ = evalCpPowerSeries p z _
  rw [SubmonoidClass.coe_finsetProd]; rfl

theorem evalCpPowerSeries_division {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) (c : (Fin h → ZMod (p ^ k)) → ℂ_[p])
    (g : Fin h → MvPowerSeries (Fin h) ℂ_[p]) (hg : ∀ i, g i ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) :
    evalCpPowerSeries p z (∑ a, c a • oneAddXMonomial p a + ∑ i, torsionSeries p k i * g i) = groupRingEvalAtRoots p c fun m => 1 + z m := by
  have hzn : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hz m)
  have h1 := co_ev_sum p hzn Finset.univ (fun a => MvPowerSeries.C (c a)) (fun a => oneAddXMonomial p a)
    (fun a => (gaussNormLe_C p _).1) fun a => (u_ev p a).1
  have h2 := co_ev_sum p hzn Finset.univ (torsionSeries p k) g (omega_mem_tateAlgebraEqualRadius p k) hg
  simp only [MvPowerSeries.smul_eq_C_mul]
  rw [evalCpPowerSeries_add p hzn h1.1 h2.1, h1.2, h2.2]
  simp only [eval_omega_torsionPoint_eq_zero p hz, zero_mul, Finset.sum_const_zero, add_zero, evalCpPowerSeries_C₂, (u_ev p _).2 z hz, groupRingEvalAtRoots]

theorem directionalDerivation_omega (k : ℕ) (y : Fin h → ℂ_[p]) (i : Fin h) : directionalDerivation p y (torsionSeries p k i) =
    MvPowerSeries.C (((p ^ k : ℕ) : ℂ_[p]) * y i) * (1 + MvPowerSeries.X i) ^ (p ^ k) := by
  have hN : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  unfold directionalDerivation invariantDerivationPadicComplex powerSeriesPartialDeriv torsionSeries
  simp only [map_sub, MvPowerSeries.pderiv_pow, map_add, MvPowerSeries.pderiv_one, zero_add, sub_zero]
  rw [Finset.sum_eq_single i (fun l _ hl => by rw [MvPowerSeries.pderiv_X_of_ne (Ne.symm hl)]; simp) (by simp),
    MvPowerSeries.pderiv_X_self, MvPowerSeries.smul_eq_C_mul, map_mul, map_natCast]
  obtain ⟨n, hn⟩ : ∃ n, p ^ k = n + 1 := ⟨p ^ k - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel]
  ring

theorem leading_form_sum_prod_key {ι : Type} [Fintype ι] {j : ℕ} (w : ι → List (Fin h)) (c : ι → MvPowerSeries (Fin h) ℂ_[p])
    (hw : ∀ t, (w t).length = j) (hc : ∀ t, c t ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k))
    (y : Fin h → ℂ_[p]) {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) :
    evalCpPowerSeries p z ((directionalDerivation p y)^[j] (∑ t, ((w t).map (torsionSeries p k)).prod * c t)) =
      (j.factorial : ℂ_[p]) * ((p ^ k : ℕ) : ℂ_[p]) ^ j * ∑ t, ((w t).map y).prod * evalCpPowerSeries p z (c t) := by
  have hzn : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hz m)
  obtain ⟨τ, hτ⟩ := taylorSeriesAtTorsionPoint_holds p h k z y hz
  set N : ℂ_[p] := ((p ^ k : ℕ) : ℂ_[p]) with hN
  let o : Fin h → tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) := fun i => ⟨torsionSeries p k i, omega_mem_tateAlgebraEqualRadius p k i⟩
  have h1 : ∀ i, ∃ u : PowerSeries ℂ_[p], τ (o i) = PowerSeries.X * u ∧ PowerSeries.constantCoeff u = N * y i := by
    intro i
    have a0 := hτ (o i) 0
    have a1 := hτ (o i) 1
    simp only [o, Function.iterate_zero, id, eval_omega_torsionPoint_eq_zero p hz, zero_div, PowerSeries.coeff_zero_eq_constantCoeff] at a0
    obtain ⟨u, hu⟩ := PowerSeries.X_dvd_iff.2 a0
    refine ⟨u, hu, ?_⟩
    rw [hu, PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff] at a1
    rw [a1, Function.iterate_one]
    show evalCpPowerSeries p z (directionalDerivation p y (torsionSeries p k i)) / _ = _
    rw [directionalDerivation_omega, evalCpPowerSeries_mul p hzn (gaussNormLe_C p _).1 (gaussNormLe_pow p (gaussNormLe_one_add_X p i) _).1, evalCpPowerSeries_C₂, evalCpPowerSeries_one_add_X_pow p hz, hz i]
    simp [hN]
  have h2 : ∀ l : List (Fin h), ∃ u : PowerSeries ℂ_[p], τ (l.map o).prod = PowerSeries.X ^ l.length * u ∧
      PowerSeries.constantCoeff u = N ^ l.length * (l.map y).prod := by
    intro l
    induction l with
    | nil => exact ⟨1, by simp, by simp⟩
    | cons i l ih =>
      obtain ⟨u, e1, e2⟩ := h1 i
      obtain ⟨v, e3, e4⟩ := ih
      refine ⟨u * v, ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, map_mul, e1, e3, List.length_cons]; ring
      · rw [List.map_cons, List.prod_cons, map_mul, e2, e4, List.length_cons]; ring
  have h3 := hτ (∑ t, ((w t).map o).prod * ⟨c t, hc t⟩) j
  have h4 : ((∑ t, ((w t).map o).prod * ⟨c t, hc t⟩ : tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) :
      MvPowerSeries (Fin h) ℂ_[p]) = ∑ t, ((w t).map (torsionSeries p k)).prod * c t := by
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_list_prod, List.map_map]; rfl
  have hj : (j.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
  rw [h4, eq_div_iff hj] at h3
  rw [← h3, map_sum, map_sum, mul_comm, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨u, e1, e2⟩ := h2 (w t)
  have a0 := hτ ⟨c t, hc t⟩ 0
  have a1 := PowerSeries.coeff_X_pow_mul (u * τ ⟨c t, hc t⟩) j 0
  rw [zero_add] at a1
  rw [PowerSeries.coeff_zero_eq_constantCoeff] at a0 a1
  rw [map_mul, e1, hw t, mul_assoc, a1, map_mul, e2, a0, hw t]
  simp [mul_assoc]

end
end AbsoluteGrothendieck.InnerNilpotentPart.TateAlgebraDivision
