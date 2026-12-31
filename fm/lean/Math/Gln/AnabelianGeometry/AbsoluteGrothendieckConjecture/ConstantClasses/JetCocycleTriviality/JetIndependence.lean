import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.JetCocycleTriviality.DegreeFiltration

namespace AbsoluteGrothendieck.ConstantClassPlane.JetCocycleTriviality
open Matrix PowerSeries
noncomputable section
attribute [-instance] PowerSeries.algebraPowerSeries MvPowerSeries.algebraMvPowerSeries

theorem coeff_mul_eq_constantCoeff_mul_of_coeff_eq_zero {A : Type} [CommRing A] (a b : A⟦X⟧) (t : ℕ) (h : ∀ s < t, coeff s b = 0) :
    coeff t (a * b) = constantCoeff a * coeff t b := by
  rw [coeff_mul, Finset.sum_eq_single (0, t)]
  · simp
  · intro q hq hne
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    rw [h q.2 (by
      by_contra h2
      exact hne (Prod.ext (by simp only; omega) (by simp only; omega))), mul_zero]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h

theorem jetCocycle_eig0 {K : Type} [Field K] [CharZero K] {R : ℕ} (T : Matrix (Fin R) (Fin R) K⟦X⟧)
    (hT : (1 - T.map (constantCoeff (R := K))) * T.map (constantCoeff (R := K)) = 0) (w : Fin R → K⟦X⟧)
    (hw : ∀ r, X * derivative (R := K) (w r) + ∑ r', T r r' * w r' = w r)
    (h0 : ∀ t ≤ 1, ∀ r, coeff t (w r) = 0) (t : ℕ) : ∀ r, coeff t (w r) = 0 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t ≤ 1
    · exact h0 t ht
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
    have h1 : T.map (constantCoeff (R := K)) *ᵥ (fun r => coeff (n + 1) (w r)) =
        (-(n : K)) • fun r => coeff (n + 1) (w r) := by
      funext r
      have := congrArg (coeff (n + 1)) (hw r)
      rw [map_add, coeff_succ_X_mul, coeff_derivative, map_sum] at this
      simp only [coeff_mul_eq_constantCoeff_mul_of_coeff_eq_zero _ _ _ fun s hs => ih s hs _] at this
      simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination this
    have h2 := congrArg (· *ᵥ fun r => coeff (n + 1) (w r)) hT
    simp only [← mulVec_mulVec, h1, mulVec_smul, sub_mulVec, one_mulVec, zero_mulVec] at h2
    intro r
    have h3 := congrFun h2 r
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at h3
    have h4 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h5 : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    refine (mul_eq_zero.mp (?_ : ((n : K) * (n + 1)) * coeff (n + 1) (w r) = 0)).resolve_left (mul_ne_zero h4 h5)
    linear_combination -h3

variable {K : Type} [NontriviallyNormedField K] [CharZero K] {k R m : ℕ}

theorem coeff_eq_zero_of_sum_mem_degreeVanishingSubmodule (T C' : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)) (hT : (1 - T) * T = (X : IteratedPowerSeries K) • C')
    (e : Fin m → Fin R → IteratedPowerSeries K) (he : ∀ i, ThP T (e i) = e i)
    (hli : LinearIndependent K (fun i => fun r => restrictYZero (e i r))) (f : Fin m → K⟦X⟧)
    (hf : ∑ i, f i • e i ∈ degreeVanishingSubmodule K k R) (j : ℕ) : j < k → ∀ i, coeff j (f i) = 0 := by
  have hP : (1 - (T.map restrictYZero).map (constantCoeff (R := K))) * (T.map restrictYZero).map (constantCoeff (R := K)) = 0 := by
    have := congrArg ((constantCoeff (R := K)).comp restrictYZero).mapMatrix hT
    rw [map_mul, map_sub, map_one] at this
    refine this.trans ?_
    ext a b
    simp [restrictYZero]
  have he0 : ∀ i r, X * derivative (R := K) (restrictYZero (e i r)) + ∑ r', (T.map restrictYZero) r r' * restrictYZero (e i r') = restrictYZero (e i r) := by
    intro i r
    have := congrArg restrictYZero (congrFun (he i) r)
    rw [ThP, map_add] at this
    refine Eq.trans ?_ this
    congr 1
    · rw [PlaneEulerOperator, map_mul]
      congr 1
      · simp [restrictYZero]
      · ext n; simp [restrictYZero, coeff_derivative]
    · simp [mulVec, dotProduct, map_sum]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    refine Fintype.linearIndependent_iff.mp hli (fun i => coeff j (f i)) ?_
    funext r
    ext t
    rw [Finset.sum_apply]
    refine jetCocycle_eig0 (T.map restrictYZero) hP (fun r => ∑ i, coeff j (f i) • restrictYZero (e i r)) (fun r => ?_) (fun t ht r => ?_) t r
    · simp only [map_sum, Derivation.map_smul, Finset.mul_sum, mul_smul_comm]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.smul_sum, ← smul_add, he0]
    · have := hf r t j (by omega)
      rw [co, Finset.sum_apply, map_sum, map_sum] at this
      rw [map_sum, ← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (f i),
        coeff_mul_eq_constantCoeff_mul_of_coeff_eq_zero _ _ _ fun s hs => ih s hs (by omega) i, restrictYZero, coeff_map, mul_comm]

end
end AbsoluteGrothendieck.ConstantClassPlane.JetCocycleTriviality
