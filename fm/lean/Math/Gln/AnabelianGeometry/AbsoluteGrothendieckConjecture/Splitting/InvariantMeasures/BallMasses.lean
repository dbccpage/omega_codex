import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.InvariantMeasures.AdditiveCoboundary
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.InvariantMeasures.AffineMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.Lines
namespace AbsoluteGrothendieck.WeightTowerSplitting.InvariantMeasures
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports MvPowerSeries Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

def reductionModPrimePow (m : ℕ) (y : Fin h → ℤ_[p]) : Fin h → ZMod (p ^ m) := fun i => PadicInt.toZModPow m (y i)

theorem reduceVec_add (m : ℕ) (y z : Fin h → ℤ_[p]) : reductionModPrimePow m (y + z) = reductionModPrimePow m y + reductionModPrimePow m z :=
  funext fun i => by simp [reductionModPrimePow]
theorem reduceVec_sub (m : ℕ) (y z : Fin h → ℤ_[p]) : reductionModPrimePow m (y - z) = reductionModPrimePow m y - reductionModPrimePow m z :=
  funext fun i => by simp [reductionModPrimePow]
theorem reduceVec_eq_zero_iff (m : ℕ) (y : Fin h → ℤ_[p]) : reductionModPrimePow m y = 0 ↔ AllCoordsDvdPow m y := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  rfl
theorem reduceVec_eq_iff (m : ℕ) (y z : Fin h → ℤ_[p]) : reductionModPrimePow m y = reductionModPrimePow m z ↔ AllCoordsDvdPow m (y - z) := by
  rw [← reduceVec_eq_zero_iff, reduceVec_sub, sub_eq_zero]
theorem reduceVec_surjective₂ (m : ℕ) (b : Fin h → ZMod (p ^ m)) : ∃ y : Fin h → ℤ_[p], reductionModPrimePow m y = b :=
  ⟨fun i => ((b i).val : ℤ_[p]), funext fun i => by simp [reductionModPrimePow]⟩
theorem reduce_reduceVec_succ (m : ℕ) (y : Fin h → ℤ_[p]) : levelReduction₂ (reductionModPrimePow (m + 1) y) = reductionModPrimePow m y :=
  funext fun i => RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m (m + 1) (Nat.le_succ m)) (y i)
theorem reduceVec_vecMul (m : ℕ) (y : Fin h → ℤ_[p]) (A : Matrix (Fin h) (Fin h) ℤ_[p]) :
    reductionModPrimePow m y ᵥ* matrixModPow m A = reductionModPrimePow m (y ᵥ* A) :=
  reducedVector_vecMul_reducedMatrix m (fun _ : Fin 1 => y) 0 A

theorem co_grp (m : ℕ) (z : Fin h → ℤ_[p]) (f : padicIntMvPowerSeries p h) :
    levelCoeff₂ m (grp p z * f) = fun b => levelCoeff₂ m f (b - reductionModPrimePow m z) := by
  refine levelCoeff_eq_of_ev_eq_sum _ _ fun ξ hξ => ?_
  obtain ⟨E, hE, -, -⟩ := ((w64_EV p h).2.2 m ξ hξ).1
  rw [← hE, map_mul, hE, hE, ev_grp (w64_EV p) hξ, ev_eq_sum_levelCoeff_mul_levelMonomial f hξ, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (reductionModPrimePow m z)) _ _ fun b => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, levelCharacter_add hξ]
  show levelMonomial ξ (reductionModPrimePow m z) * _ = _
  ring

theorem ballMass_vecMul_sub_eq {A B : Matrix (Fin h) (Fin h) ℤ_[p]} (hAB : A * B = 1) (hBA : B * A = 1)
    {z : Fin h → ℤ_[p]} {f : padicIntMvPowerSeries p h} (hf : push p A f = grp p z * f) (m : ℕ) (y : Fin h → ℤ_[p]) :
    levelCoeff₂ m f (reductionModPrimePow m (y ᵥ* A - z)) = levelCoeff₂ m f (reductionModPrimePow m y) := by
  have e := congrFun (levelCoeff_push (m := m) (w64_EV p) A B hAB hBA f) (reductionModPrimePow m (y ᵥ* A))
  rw [hf, co_grp] at e
  simp only [reduceVec_vecMul, Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one] at e
  rw [reduceVec_sub, e]

theorem exists_eq_C_mul_grp_of_ballMass_eq_zero (hp2 : p ≠ 2) (f : padicIntMvPowerSeries p h) (y : Fin h → ℤ_[p])
    (hf : ∀ (m : ℕ) (b : Fin h → ZMod (p ^ m)), b ≠ reductionModPrimePow m y → levelCoeff₂ m f b = 0) :
    ∃ c : ℤ_[p], f = C c * grp p y := by
  have hG := w64_GR p h
  have hC : ∀ (c : ℤ_[p]) (m : ℕ) (b : Fin h → ZMod (p ^ m)), b ≠ 0 → levelCoeff₂ m (C c : padicIntMvPowerSeries p h) b = 0 := by
    intro c m b hb
    have e := levelCoeff_eq_of_ev_eq_sum (m := m) (C c : padicIntMvPowerSeries p h) (Pi.single 0 c) fun ξ hξ => by
      obtain ⟨E, hE, hc, -⟩ := ((w64_EV p h).2.2 m ξ hξ).1
      rw [← hE, hc, Finset.sum_eq_single 0 (fun b _ hb => by simp [hb, padicIntToComplexPadic]) (by simp)]
      simp [levelCharacter_zero]
    rw [e]; simp [hb]
  refine ⟨constantCoeff f, ?_⟩
  have e : grp p (-y) * f - C (constantCoeff f) = 0 := by
    refine eq_zero_of_ballMass_eq_zero hp2 (w64_EV p) _ ?_ fun m b hb => ?_
    · rw [map_sub, map_mul, (hG.2.2.1 _).1]; simp
    · rw [levelCoeff_sub (w64_EV p), Pi.sub_apply, hC _ m b hb, co_grp, sub_zero]
      refine hf m _ fun e => hb ?_
      rw [sub_eq_iff_eq_add, ← reduceVec_add, add_neg_cancel] at e
      rw [e, reduceVec_eq_zero_iff]; exact pPowDvd_zero _
  rw [← sub_eq_zero.1 e, mul_right_comm, ← hG.2.1, neg_add_cancel, hG.1, one_mul]

end
end AbsoluteGrothendieck.WeightTowerSplitting.InvariantMeasures
