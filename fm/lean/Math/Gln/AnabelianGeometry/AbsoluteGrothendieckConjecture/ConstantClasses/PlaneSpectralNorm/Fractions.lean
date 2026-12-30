import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.GaussNormUpperBound

namespace AbsoluteGrothendieck.ConstantClassPlane.Norm
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane.Rho
noncomputable section

section Fr
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def planeFractionSubring (S : Subring (IteratedPowerSeries K)) : Subring (IteratedPowerSeries K) where
  carrier := {f | ∃ Q ∈ S, Q ≠ 0 ∧ Q * f ∈ S}
  zero_mem' := ⟨1, one_mem _, one_ne_zero, by simp⟩
  one_mem' := ⟨1, one_mem _, one_ne_zero, by simp⟩
  add_mem' := by
    rintro a b ⟨Q, h1, h2, h3⟩ ⟨Q', h1', h2', h3'⟩
    refine ⟨Q * Q', mul_mem h1 h1', mul_ne_zero h2 h2', ?_⟩
    rw [show Q * Q' * (a + b) = Q' * (Q * a) + Q * (Q' * b) by ring]
    exact add_mem (mul_mem h1' h3) (mul_mem h1 h3')
  mul_mem' := by
    rintro a b ⟨Q, h1, h2, h3⟩ ⟨Q', h1', h2', h3'⟩
    refine ⟨Q * Q', mul_mem h1 h1', mul_ne_zero h2 h2', ?_⟩
    rw [show Q * Q' * (a * b) = (Q * a) * (Q' * b) by ring]
    exact mul_mem h3 h3'
  neg_mem' := by
    rintro a ⟨Q, h1, h2, h3⟩
    exact ⟨Q, h1, h2, by rw [mul_neg]; exact neg_mem h3⟩

theorem le_Fr {S : Subring (IteratedPowerSeries K)} {f : IteratedPowerSeries K} (hf : f ∈ S) : f ∈ planeFractionSubring S :=
  ⟨1, one_mem _, one_ne_zero, by simpa using hf⟩

theorem kC_ne_zero {c : K} (hc : c ≠ 0) : (kC c : IteratedPowerSeries K) ≠ 0 := (map_ne_zero kC).2 hc

def constantFractionSubfield (S : Subring (IteratedPowerSeries K)) : Subfield K where
  toSubring := (planeFractionSubring S).comap kC
  inv_mem' := by
    intro c hc0
    have hc1 : kC c ∈ planeFractionSubring S := Subring.mem_comap.1 hc0
    obtain ⟨Q, h1, h2, h3⟩ := hc1
    refine Subring.mem_comap.2 ?_
    by_cases hc : c = 0
    · rw [hc, inv_zero, map_zero]
      exact zero_mem _
    · refine ⟨Q * kC c, h3, mul_ne_zero h2 (kC_ne_zero hc), ?_⟩
      rwa [mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, mul_one]

theorem mem_FrK {S : Subring (IteratedPowerSeries K)} {c : K} : c ∈ constantFractionSubfield S ↔ kC c ∈ planeFractionSubring S := Iff.rfl

theorem co_mon (c : K) (q : ℕ × ℕ) (i j : ℕ) :
    co (kC c * (PowerSeries.X : IteratedPowerSeries K) ^ q.1 * planeY K ^ q.2) i j = if (i, j) = q then c else 0 := by
  obtain ⟨a, b⟩ := q
  rw [mul_right_comm, planeY, ← map_pow, kC, RingHom.comp_apply, ← map_mul, co, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow]
  by_cases h1 : i = a
  · simp [h1, PowerSeries.coeff_X_pow]
  · simp [h1]
end Fr

section Gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G K] (S : W4Base p K G)

theorem leafSeriesToPlane_C_eq_const (c : Fin S.g → K) (a : K) : leafSeriesToPlane S c (MvPowerSeries.C a) = kC a := by
  rw [leafSeriesToPlane_apply, MvPowerSeries.subst_C, ← twoVariableSeriesEquivPlane_spec.2.1]

theorem leafSeriesToPlane_X (c : Fin S.g → K) (i : Fin S.g) :
    leafSeriesToPlane S c (MvPowerSeries.X i) = kC (c i) * if i = 0 then PowerSeries.X else planeY K := by
  rw [leafSeriesToPlane_apply, MvPowerSeries.subst_X (sub_has S c), leafPlaneSubst, map_mul, twoVariableSeriesEquivPlane_spec.2.1, planeVariableIndex]
  split_ifs
  · rw [twoVariableSeriesEquivPlane_spec.2.2.1]
  · rw [twoVariableSeriesEquivPlane_spec.2.2.2, planeY]

theorem mon_OP (F : Subfield K) (d : Fin S.g →₀ ℕ) {a : K} (ha : a ∈ F) :
    MvPowerSeries.monomial d a ∈ S.PolydiscTateAlgebra F := by
  classical
  refine Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_monomial _ _ _, fun I => ?_⟩
  rw [MvPowerSeries.coeff_monomial]
  split_ifs
  · exact ha
  · exact zero_mem _
end Gen

end
end AbsoluteGrothendieck.ConstantClassPlane.Norm
