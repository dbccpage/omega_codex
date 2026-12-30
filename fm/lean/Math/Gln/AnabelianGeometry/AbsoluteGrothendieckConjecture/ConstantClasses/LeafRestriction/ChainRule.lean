import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LeafRestriction.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.RestrictionSplitting.SeriesDecomposition

namespace AbsoluteGrothendieck.ConstantClassPlane.Rho
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.W71.Ti Filter Topology
noncomputable section

theorem planeCoeff_sum {K : Type} [NontriviallyNormedField K] [CharZero K] {ι : Type} (t : Finset ι) (f : ι → IteratedPowerSeries K)
    (i j : ℕ) : co (∑ a ∈ t, f a) i j = ∑ a ∈ t, co (f a) i j := by
  simp only [co, map_sum]

theorem eq_zero_of_eq_sum_mul_partial {K : Type} [NontriviallyNormedField K] [CharZero K] {α : Type} {d : ℕ} (M : Set α)
    (part : α → Fin d → α) (hM : ∀ f ∈ M, ∀ i, part f i ∈ M) (Δ : α → IteratedPowerSeries K) (ξ : Fin d → IteratedPowerSeries K)
    (hξ : ∀ i, co (ξ i) 0 0 = 0) (h : ∀ f ∈ M, Δ f = ∑ i, ξ i * Δ (part f i)) : ∀ f ∈ M, Δ f = 0 := by
  have key : ∀ k : ℕ, ∀ f ∈ M, ∀ i j, i + j < k → co (Δ f) i j = 0 := by
    intro k
    induction k with
    | zero => intro f _ i j hij; omega
    | succ k ih =>
      intro f hf i j hij
      rw [h f hf, planeCoeff_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [co_mul]
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha hb
      by_cases h0 : a.1 = 0 ∧ b.1 = 0
      · rw [h0.1, h0.2, hξ, zero_mul]
      · rw [ih _ (hM f hf l) a.2 b.2 (by omega), mul_zero]
  intro f hf
  refine co_ext fun i j => ?_
  rw [key (i + j + 1) f hf i j (by omega)]
  simp [co]

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G K] (S : W4Base p K G)

theorem leafSeriesToPlane_C (c : Fin S.g → K) (a : K) : leafSeriesToPlane S c (MvPowerSeries.C a) = kC a := by
  rw [leafSeriesToPlane_apply, MvPowerSeries.subst_C]
  exact twoVariableSeriesEquivPlane_spec.2.1 a

theorem levelLeafSeriesToPlane_X0 (c : Fin S.g → K) : leafSeriesToPlane S c (MvPowerSeries.X 0) = kC (c 0) * PowerSeries.X := by
  rw [leafSeriesToPlane_apply, MvPowerSeries.subst_X (sub_has S c), leafPlaneSubst, map_mul, twoVariableSeriesEquivPlane_spec.2.1, planeVariableIndex, if_pos rfl,
    twoVariableSeriesEquivPlane_spec.2.2.1]

theorem rho0_X_succ (c : Fin S.g → K) (l : Fin S.e) :
    leafSeriesToPlane S c (MvPowerSeries.X l.succ) = kC (c l.succ) * PowerSeries.C PowerSeries.X := by
  rw [leafSeriesToPlane_apply, MvPowerSeries.subst_X (sub_has S c), leafPlaneSubst, map_mul, twoVariableSeriesEquivPlane_spec.2.1, planeVariableIndex,
    if_neg (Fin.succ_ne_zero l), twoVariableSeriesEquivPlane_spec.2.2.2]

theorem eulerDerivation_kC (a : K) : PlaneEulerOperator (kC a) = 0 := eulerDerivation_C _

theorem eulerDerivation_sum {ι : Type} (t : Finset ι) (f : ι → IteratedPowerSeries K) : PlaneEulerOperator (∑ a ∈ t, f a) = ∑ a ∈ t, PlaneEulerOperator (f a) := by
  simp only [PlaneEulerOperator, map_sum, Finset.mul_sum]

theorem eulerDerivation_rho0_chain_rule (c : Fin S.g → K) (f : S.PS) :
    PlaneEulerOperator (leafSeriesToPlane S c f) = kC (c 0) * PowerSeries.X * leafSeriesToPlane S c (MvPowerSeries.pderiv (R := K) 0 f) := by
  have hX : ∀ i, PlaneEulerOperator (leafSeriesToPlane S c (MvPowerSeries.X i)) =
      kC (c 0) * PowerSeries.X * leafSeriesToPlane S c (MvPowerSeries.pderiv (R := K) 0 (MvPowerSeries.X i : S.PS)) := by
    intro i
    refine Fin.cases ?_ (fun l => ?_) i
    · rw [levelLeafSeriesToPlane_X0, planeEulerOperator_mul, eulerDerivation_kC, eulerDerivation_X, MvPowerSeries.pderiv_X_self, map_one]
      ring
    · rw [rho0_X_succ, planeEulerOperator_mul, eulerDerivation_kC, eulerDerivation_C, MvPowerSeries.pderiv_X_of_ne (Fin.succ_ne_zero l), map_zero]
      ring
  refine sub_eq_zero.1 (eq_zero_of_eq_sum_mul_partial (Set.univ : Set S.PS) firstVariableQuotient (fun _ _ _ => trivial)
    (fun f => PlaneEulerOperator (leafSeriesToPlane S c f) - kC (c 0) * PowerSeries.X * leafSeriesToPlane S c (MvPowerSeries.pderiv (R := K) 0 f))
    (fun i => leafSeriesToPlane S c (MvPowerSeries.X i)) (fun i => ?_) (fun f _ => ?_) f trivial)
  · refine Fin.cases ?_ (fun l => ?_) i
    · rw [levelLeafSeriesToPlane_X0]; simp [co, kC]
    · rw [rho0_X_succ]; simp [co, kC]
  · conv_lhs => rw [eq_C_add_sum_X_mul_firstVariableQuotient f]
    rw [map_add, map_add, map_sum, map_sum, planeEulerOperator_add, leafSeriesToPlane_C, eulerDerivation_kC, MvPowerSeries.pderiv_C, zero_add, zero_add,
      map_sum, eulerDerivation_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, planeEulerOperator_mul, hX, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring

theorem eulerDerivation_rho_eq_rho_dA (c : Fin S.g → K) {L : LeafData S} (Y : leafFunctionData S L) (n : ℕ) (t : K) (ht : c 0 = (p : K) ^ n * t)
    (x : S.Ainf) : PlaneEulerOperator (leafRingToPlane S c x) = kC t * PowerSeries.X * leafRingToPlane S c (Y.dA n x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp [PlaneEulerOperator]
  | add y z hy hz => rw [map_add, map_add, map_add, map_add, planeEulerOperator_add, hy, hz, mul_add]
  | single a f =>
    have hm : (Ideal.Quotient.mk (Ideal.span S.rel)) (AddMonoidAlgebra.single a f) = S.mono a f := rfl
    rw [hm, Y.levelDeriv_monomial, leafRingToPlane_mono, leafRingToPlane_mono, planeEulerOperator_mul, eulerDerivation_ex, eulerDerivation_rho0_chain_rule, map_mul (leafSeriesToPlane S c), map_add,
      map_mul (leafSeriesToPlane S c), leafSeriesToPlane_C, leafSeriesToPlane_C, ht]
    simp only [map_mul]
    ring

end
end AbsoluteGrothendieck.ConstantClassPlane.Rho
