import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.ComponentAtMovingPoint

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar

section
variable {k S : Type} [Field k] [IsAlgClosed k] [CommRing S] [Algebra k S] [IsLocalRing S] [Module.Finite k S]

variable (k S) in
theorem exists_algHom_ker_eq_maximalIdeal : ∃ e : S →ₐ[k] k, ∀ s, e s = 0 ↔ s ∈ IsLocalRing.maximalIdeal S := by
  have : Module.Finite k (IsLocalRing.ResidueField S) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom k S (IsLocalRing.ResidueField S)).toLinearMap
      IsLocalRing.residue_surjective
  have hb : Function.Bijective (algebraMap k (IsLocalRing.ResidueField S)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let E : k ≃ₐ[k] IsLocalRing.ResidueField S := AlgEquiv.ofBijective (Algebra.ofId k _) hb
  refine ⟨(E.symm : IsLocalRing.ResidueField S →ₐ[k] k).comp (IsScalarTower.toAlgHom k S _), fun s => ?_⟩
  rw [← IsLocalRing.residue_eq_zero_iff]
  exact EmbeddingLike.map_eq_zero_iff (f := E.symm)

omit [IsAlgClosed k] in
variable (k S) in
include k in
theorem exists_maximalIdeal_pow_eq_bot₂ : ∃ N, IsLocalRing.maximalIdeal S ^ N = ⊥ := by
  have : IsArtinianRing S := IsArtinianRing.of_finite k S
  have h := IsArtinianRing.isNilpotent_jacobson_bot (R := S)
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at h
  obtain ⟨N, hN⟩ := h
  exact ⟨N, hN⟩

theorem algHom_X_mem_maximalIdeal {g : ℕ} (π : MvPowerSeries (Fin g) k →ₐ[k] S) (i : Fin g) :
    π (MvPowerSeries.X i) ∈ IsLocalRing.maximalIdeal S := by
  obtain ⟨e, he⟩ := exists_algHom_ker_eq_maximalIdeal k S
  rw [← he]
  by_contra hc
  have hu : IsUnit (MvPowerSeries.X i - algebraMap k (MvPowerSeries (Fin g) k) (e (π (MvPowerSeries.X i)))) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simpa [MvPowerSeries.algebraMap_apply] using hc
  have h2 : e (π (MvPowerSeries.X i - algebraMap k (MvPowerSeries (Fin g) k) (e (π (MvPowerSeries.X i))))) = 0 := by
    rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, sub_eq_zero]; rfl
  exact ((he _).1 h2) (hu.map π)
end

section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S]

theorem algHom_powerSeries_mk_eq_sum_of_nilpotent (Ψ : PowerSeries k →ₐ[k] S) {N : ℕ} (hN : Ψ PowerSeries.X ^ N = 0) (c : ℕ → k) :
    Ψ (PowerSeries.mk c) = ∑ m ∈ Finset.range N, c m • Ψ PowerSeries.X ^ m := by
  have key : PowerSeries.mk c = ∑ m ∈ Finset.range N, c m • (PowerSeries.X : PowerSeries k) ^ m +
      PowerSeries.X ^ N * PowerSeries.mk fun m => c (m + N) := by
    ext n
    rw [map_add, map_sum, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
    simp only [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range, PowerSeries.coeff_mk]
    by_cases h : n < N
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_pos (by omega), zero_add, Nat.sub_add_cancel (by omega)]
  rw [key, map_add, map_sum, map_mul, map_pow, hN, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun m _ => by rw [map_smul, map_pow]

theorem map_component_eq_sum_of_nilpotent {F : Type} [Field F] [Algebra k F] {g : ℕ} (θ : Fin g → F →ₐ[k] LaurentSeries k)
    (π : MvPowerSeries (Fin g) k →ₐ[k] S) (Q : ℕ) (i : Fin g) (r : ℕ) (h : F) {N : ℕ}
    (hN : π (MvPowerSeries.X i) ^ N = 0) :
    π (al θ Q i r h) = ∑ m ∈ Finset.range N, (θ i h).coeff (r + Q * m - Q) • π (MvPowerSeries.X i) ^ m := by
  have ha : PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries (Fin g) k) := PowerSeries.HasSubst.X i
  have h1 := algHom_powerSeries_mk_eq_sum_of_nilpotent (π.comp (PowerSeries.substAlgHom ha)) (N := N)
    (by rw [AlgHom.comp_apply, PowerSeries.substAlgHom_X]; exact hN) (fun j : ℕ => (θ i h).coeff (r + Q * j - Q))
  rw [AlgHom.comp_apply, AlgHom.comp_apply, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom] at h1
  exact h1

def principalPartCoeff (l : ℕ → S) (T : S) (Q N : ℕ) (j : ℤ) : S :=
  ∑ r ∈ Finset.range Q, ∑ m ∈ Finset.range N, if j = (Q : ℤ) - 1 - r - Q * m then l r * T ^ m else 0

theorem ph_recurrence_of_neg (l : ℕ → S) {T : S} (Q : ℕ) {N : ℕ} (hT : T ^ N = 0) {j : ℤ} (hj : j < 0) :
    principalPartCoeff l T Q N j = T * principalPartCoeff l T Q N (j + Q) := by
  rw [principalPartCoeff, principalPartCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  have h1 := Finset.sum_range_succ (fun m : ℕ => if j = (Q : ℤ) - 1 - r - Q * m then l r * T ^ m else 0) N
  have h2 := Finset.sum_range_succ' (fun m : ℕ => if j = (Q : ℤ) - 1 - r - Q * m then l r * T ^ m else 0) N
  rw [h1] at h2
  have h3 : (if j = (Q : ℤ) - 1 - r - Q * (N : ℕ) then l r * T ^ N else 0) = 0 := by
    rw [hT, mul_zero, ite_self]
  have h4 : (if j = (Q : ℤ) - 1 - r - Q * ((0 : ℕ) : ℤ) then l r * T ^ 0 else 0) = 0 := by
    rw [if_neg]; push_cast; omega
  rw [h3, h4, add_zero, add_zero] at h2
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hc : j = (Q : ℤ) - 1 - r - Q * ((m + 1 : ℕ) : ℤ)
  · rw [if_pos hc, if_pos (by rw [hc]; push_cast; ring), pow_succ]; ring
  · rw [if_neg hc, if_neg (fun h => hc (by push_cast; linarith)), mul_zero]

theorem ph_succ_zero (l : ℕ → S) (T : S) (q : ℕ) {N : ℕ} (hN : 0 < N) : principalPartCoeff l T (q + 1) N 0 = l q := by
  rw [principalPartCoeff, Finset.sum_eq_single q, Finset.sum_eq_single 0]
  · rw [if_pos (by push_cast; ring), pow_zero, mul_one]
  · intro m _ hm
    rw [if_neg]
    intro h
    push_cast at h
    have : (0 : ℤ) < (q + 1) * m := by positivity
    nlinarith
  · intro h; exact absurd (Finset.mem_range.2 hN) h
  · intro r hr hq
    rw [Finset.mem_range] at hr
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]
    intro h
    push_cast at h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Nat.cast_zero, mul_zero] at h
      omega
    · have h5 : ((q : ℤ) + 1) * 1 ≤ (q + 1) * m :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity)
      omega
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self q)) h
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
