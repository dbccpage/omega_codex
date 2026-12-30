import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.InvariantMeasures.BallMasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.InvariantMeasures.AffineIterateValuation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.InvariantMeasures.OrbitSum
namespace AbsoluteGrothendieck.WeightTowerSplitting.InvariantMeasures
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

def PreservesBallMasses (f : padicIntMvPowerSeries p h) (T : (Fin h → ℤ_[p]) → Fin h → ℤ_[p]) : Prop :=
  ∀ (m : ℕ) (z : Fin h → ℤ_[p]), levelCoeff₂ m f (reductionModPrimePow m (T z)) = levelCoeff₂ m f (reductionModPrimePow m z)
def IsMovedBySymmetry (f : padicIntMvPowerSeries p h) (y : Fin h → ℤ_[p]) (m : ℕ) : Prop :=
  ∃ (T : (Fin h → ℤ_[p]) → Fin h → ℤ_[p]) (A : Matrix (Fin h) (Fin h) ℤ_[p]) (v : ℕ),
    v ≤ m ∧ IsAffineWithLinearPart T A ∧ IsOneModPrime A ∧ PreservesBallMasses f T ∧ HasExactValuation v (T y - y)

theorem preservesBallMasses_iterate {f : padicIntMvPowerSeries p h} {T : (Fin h → ℤ_[p]) → Fin h → ℤ_[p]} (hT : PreservesBallMasses f T) (n : ℕ) :
    PreservesBallMasses f T^[n] := by
  induction n with
  | zero => intro m z; rfl
  | succ n ih => intro m z; rw [Function.iterate_succ_apply', hT, ih]

theorem affine_sub_self_eq {T : (Fin h → ℤ_[p]) → Fin h → ℤ_[p]} {A : Matrix (Fin h) (Fin h) ℤ_[p]} (hT : IsAffineWithLinearPart T A)
    (y y' : Fin h → ℤ_[p]) : T y' - y' = (T y - y) + ((y' - y) ᵥ* A - (y' - y)) := by
  have e := hT y (y' - y)
  rw [add_sub_cancel] at e
  rw [e]; abel

theorem isMovedBySymmetry_succ_of_reduction_eq {f : padicIntMvPowerSeries p h} {y y' : Fin h → ℤ_[p]} {m : ℕ} (hy : IsMovedBySymmetry f y m)
    (e : reductionModPrimePow m y' = reductionModPrimePow m y) : IsMovedBySymmetry f y' (m + 1) := by
  obtain ⟨T, A, v, hv, hT, hA, hI, hE⟩ := hy
  refine ⟨T, A, v, by omega, hT, hA, hI, ?_⟩
  rw [affine_sub_self_eq hT y y']
  exact hasExactValuation_add hE (pPowDvd_of_le (by omega) (hA m _ ((reduceVec_eq_iff m _ _).1 e)))

theorem pow_dvd_ballMass_of_isMovedBySymmetry (hp2 : p ≠ 2) (f : padicIntMvPowerSeries p h) (k : ℕ) : ∀ (m : ℕ) (y : Fin h → ℤ_[p]), IsMovedBySymmetry f y m →
    (p : ℤ_[p]) ^ k ∣ levelCoeff₂ m f (reductionModPrimePow m y) := by
  induction k with
  | zero => intro m y _; simp
  | succ k ih =>
    intro m y hy
    obtain ⟨T0, A0, v, hv, hT0, hA0, hI0, hE0⟩ := id hy
    have hE := hasExactValuation_iterate_prime_pow hp2 hT0 hA0 hE0 (m - v)
    have hT := affine_iterate hT0 (p ^ (m - v))
    have hA := congrOneModP_pow hA0 (p ^ (m - v))
    have hI := preservesBallMasses_iterate hI0 (p ^ (m - v))
    rw [Nat.add_sub_cancel' hv] at hE
    generalize T0^[p ^ (m - v)] = T at hE hT hI
    generalize A0 ^ p ^ (m - v) = A at hT hA
    have lift : ∀ b ∈ Finset.univ.filter (fun b : Fin h → ZMod (p ^ (m + 1)) => levelReduction₂ b = reductionModPrimePow m y),
        ∃ y', reductionModPrimePow (m + 1) y' = b ∧ reductionModPrimePow m y' = reductionModPrimePow m y ∧
          b + reductionModPrimePow (m + 1) (T y - y) = reductionModPrimePow (m + 1) (T y') := fun b hb => by
      obtain ⟨y', rfl⟩ := reduceVec_surjective₂ (m + 1) b
      have e := (Finset.mem_filter.1 hb).2
      rw [reduce_reduceVec_succ] at e
      refine ⟨y', rfl, e, ?_⟩
      rw [← reduceVec_add, eq_comm, reduceVec_eq_iff, ← sub_sub, affine_sub_self_eq hT y y', add_sub_cancel_left]
      exact hA m _ ((reduceVec_eq_iff m _ _).1 e)
    rw [levelCoeff_eq_sum_fiber_succ]
    refine pow_succ_dvd_sum_of_translation_invariant (reductionModPrimePow (m + 1) (T y - y)) (fun e => hE.2 ((reduceVec_eq_zero_iff _ _).1 e)) ?_ _ k _
      (fun b hb => ?_) (fun b hb => ?_) fun b hb => ?_
    · have e : reductionModPrimePow (m + 1) ((p : ℤ_[p]) • (T y - y)) = 0 := (reduceVec_eq_zero_iff _ _).2 (pPowDvd_succ_p_smul hE.1)
      rw [← e]
      funext i
      simp only [reductionModPrimePow, Pi.smul_apply, smul_eq_mul, map_mul, map_natCast, nsmul_eq_mul]
    · obtain ⟨y', rfl, e, -⟩ := lift b hb
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [← reduceVec_add, reduce_reduceVec_succ, reduceVec_add, e, (reduceVec_eq_zero_iff _ _).2 hE.1, add_zero]
    · obtain ⟨y', rfl, -, e⟩ := lift b hb
      rw [e, hI]
    · obtain ⟨y', rfl, e, -⟩ := lift b hb
      exact ih _ _ (isMovedBySymmetry_succ_of_reduction_eq hy e)

theorem ballMass_eq_zero_of_isMovedBySymmetry (hp2 : p ≠ 2) (f : padicIntMvPowerSeries p h) {m : ℕ} {y : Fin h → ℤ_[p]} (hy : IsMovedBySymmetry f y m) :
    levelCoeff₂ m f (reductionModPrimePow m y) = 0 :=
  PadicInt.ext_of_toZModPow.1 fun k => by
    rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact pow_dvd_ballMass_of_isMovedBySymmetry hp2 f k m y hy

theorem ballMass_eq_zero_of_forall_isMovedBySymmetry (hp2 : p ≠ 2) (f : padicIntMvPowerSeries p h) (n : ℕ) : ∀ (m : ℕ) (c : Fin h → ℤ_[p]),
    (∀ y, reductionModPrimePow m y = reductionModPrimePow m c → IsMovedBySymmetry f y (m + n)) → levelCoeff₂ m f (reductionModPrimePow m c) = 0 := by
  induction n with
  | zero => intro m c hc; exact ballMass_eq_zero_of_isMovedBySymmetry hp2 f (hc c rfl)
  | succ n ih =>
    intro m c hc
    rw [levelCoeff_eq_sum_fiber_succ]
    refine Finset.sum_eq_zero fun b hb => ?_
    obtain ⟨y', rfl⟩ := reduceVec_surjective₂ (m + 1) b
    have e := (Finset.mem_filter.1 hb).2
    refine ih _ _ fun y hy => ?_
    rw [add_right_comm, add_assoc]
    exact hc y (by rw [← reduce_reduceVec_succ, hy, e])

end
end AbsoluteGrothendieck.WeightTowerSplitting.InvariantMeasures
