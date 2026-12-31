import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.All
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormalFormUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.TranslationExponentialSums

namespace AbsoluteGrothendieck.ConstantClassPlane.Rho
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section

section Gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G K] (S : W4Base p K G)

def planeVariableIndex (i : Fin S.g) : Fin 2 := if i = 0 then 0 else 1

def leafPlaneSubst (c : Fin S.g → K) (i : Fin S.g) : MvPowerSeries (Fin 2) K :=
  MvPowerSeries.C (c i) * MvPowerSeries.X (planeVariableIndex S i)

theorem sub_has (c : Fin S.g → K) : MvPowerSeries.HasSubst (leafPlaneSubst S c) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by simp [leafPlaneSubst]

def twoVariableSeriesEquivPlane : MvPowerSeries (Fin 2) K ≃+* IteratedPowerSeries K := Classical.choose (exists_equiv_eq_toPl (K := K))

theorem twoVariableSeriesEquivPlane_spec : (∀ f, twoVariableSeriesEquivPlane (K := K) f = toPlaneSeries f) ∧ (∀ a : K, twoVariableSeriesEquivPlane (MvPowerSeries.C a) = kC a) ∧
    twoVariableSeriesEquivPlane (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) = PowerSeries.X ∧
    twoVariableSeriesEquivPlane (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K) = PowerSeries.C PowerSeries.X :=
  Classical.choose_spec (exists_equiv_eq_toPl (K := K))

theorem planeCoeff_twoVariableSeriesEquivPlane (f : MvPowerSeries (Fin 2) K) (i j : ℕ) :
    co (twoVariableSeriesEquivPlane f) i j = MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) f := by
  rw [twoVariableSeriesEquivPlane_spec.1, co, toPlaneSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

def leafSeriesToPlane (c : Fin S.g → K) : S.PS →+* IteratedPowerSeries K :=
  (twoVariableSeriesEquivPlane (K := K)).toRingHom.comp (MvPowerSeries.substAlgHom (R := K) (sub_has S c)).toRingHom

theorem leafSeriesToPlane_apply (c : Fin S.g → K) (f : S.PS) :
    leafSeriesToPlane S c f = twoVariableSeriesEquivPlane (MvPowerSeries.subst (leafPlaneSubst S c) f) := by
  simp [leafSeriesToPlane]

theorem leafPlaneSubst_pow (c : Fin S.g → K) (s : Fin S.g) (k : ℕ) :
    leafPlaneSubst S c s ^ k = MvPowerSeries.monomial (Finsupp.single (planeVariableIndex S s) k) (c s ^ k) := by
  rw [leafPlaneSubst, mul_pow, ← map_pow, MvPowerSeries.X_pow_eq, ← MvPowerSeries.monomial_zero_eq_C_apply,
    MvPowerSeries.monomial_mul_monomial, zero_add, mul_one]

theorem coeff_subst_exp_single (c : Fin S.g → K) (i : Fin S.g) (b : K) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.subst (leafPlaneSubst S c) (S.expLin (Pi.single i b))) =
      if e = Finsupp.single (planeVariableIndex S i) (e (planeVariableIndex S i)) then
        (c i * b) ^ (e (planeVariableIndex S i)) / ((e (planeVariableIndex S i)).factorial : K) else 0 := by
  classical
  set m := e (planeVariableIndex S i) with hm
  rw [MvPowerSeries.coeff_subst (sub_has S c)]
  have hprod : ∀ d : Fin S.g →₀ ℕ, (d.prod fun s k => leafPlaneSubst S c s ^ k) =
      ∏ s, MvPowerSeries.monomial (Finsupp.single (planeVariableIndex S s) (d s)) (c s ^ d s) := by
    intro d
    rw [Finsupp.prod_fintype _ _ (fun s => by simp)]
    exact Finset.prod_congr rfl fun s _ => leafPlaneSubst_pow S c s (d s)
  have hsing : ∀ k : ℕ, ((Finsupp.single i k).prod fun s k => leafPlaneSubst S c s ^ k) =
      MvPowerSeries.monomial (Finsupp.single (planeVariableIndex S i) k) (c i ^ k) := by
    intro k
    rw [hprod, Fintype.prod_eq_single i]
    · simp
    · intro t ht
      simp [Finsupp.single_apply, Ne.symm ht, MvPowerSeries.monomial_zero_eq_C_apply]
  have hz : ∀ d : Fin S.g →₀ ℕ, (∃ k, k ≠ i ∧ d k ≠ 0) →
      MvPowerSeries.coeff d (S.expLin (Pi.single i b)) = 0 := by
    rintro d ⟨k, hk, hd⟩
    rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_coeff_expLin]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Pi.single_eq_of_ne hk, zero_pow hd])
  rw [finsum_eq_single _ (Finsupp.single i m)]
  · rw [hsing, MvPowerSeries.coeff_monomial, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_coeff_expLin,
      Fintype.prod_eq_single i]
    · split_ifs <;> simp [mul_pow, smul_eq_mul] <;> ring
    · intro t ht
      simp [Finsupp.single_apply, Ne.symm ht, Pi.single_eq_of_ne ht]
  · intro d hd
    by_cases h : ∃ k, k ≠ i ∧ d k ≠ 0
    · rw [hz d h, zero_smul]
    · push Not at h
      have hd' : d = Finsupp.single i (d i) := by
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [h k hk, Finsupp.single_apply, Ne.symm hk]
      rw [hd', hsing, MvPowerSeries.coeff_monomial, if_neg, smul_zero]
      intro he
      apply hd
      rw [hd', hm, he]
      simp

theorem levelLeafSeriesToPlane_single (c : Fin S.g → K) (i : Fin S.g) (b : K) :
    leafSeriesToPlane S c (S.expLin (Pi.single i b)) = ex (if i = 0 then c i * b else 0) (if i = 0 then 0 else c i * b) := by
  apply co_ext
  intro a k
  rw [leafSeriesToPlane_apply, planeCoeff_twoVariableSeriesEquivPlane, coeff_subst_exp_single, co_ex]
  by_cases hi : i = 0
  · have hj : planeVariableIndex S i = 0 := by simp [planeVariableIndex, hi]
    rw [hj]
    by_cases hk : k = 0 <;> simp [hi, hk]
  · have hj : planeVariableIndex S i = 1 := by simp [planeVariableIndex, hi]
    rw [hj]
    by_cases ha : a = 0 <;> simp [hi, ha]

theorem prod_planeExp {ι : Type} (t : Finset ι) (f g : ι → K) :
    ∏ i ∈ t, ex (f i) (g i) = ex (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [ex_zero]
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, ex_add]

theorem levelLeafSeriesToPlane_expLin (c lam : Fin S.g → K) :
    leafSeriesToPlane S c (S.expLin lam) = ex (c 0 * lam 0) (∑ l : Fin S.e, c l.succ * lam l.succ) := by
  have hl : lam = ∑ i, Pi.single i (lam i) := (Finset.univ_sum_single lam).symm
  conv_lhs => rw [hl]
  rw [AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.F2Core.expLin_sum (S := S), map_prod]
  simp_rw [levelLeafSeriesToPlane_single]
  rw [prod_planeExp]
  congr 1
  · simp [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ, Fin.succ_ne_zero]

def planeMonomialExponent (d : Fin S.g →₀ ℕ) : Fin 2 →₀ ℕ := ∑ s, Finsupp.single (planeVariableIndex S s) (d s)

theorem planeMonomialExponent_apply (d : Fin S.g →₀ ℕ) : planeMonomialExponent S d 0 = d 0 ∧ planeMonomialExponent S d 1 = ∑ l : Fin S.e, d l.succ := by
  have h0 : planeVariableIndex S 0 = 0 := by simp [planeVariableIndex]
  have h1 : ∀ l : Fin S.e, planeVariableIndex S l.succ = 1 := fun l => by simp [planeVariableIndex, Fin.succ_ne_zero]
  constructor
  · rw [planeMonomialExponent, Finsupp.coe_finset_sum, Finset.sum_apply, Fin.sum_univ_succ, h0]
    simp [h1]
  · rw [planeMonomialExponent, Finsupp.coe_finset_sum, Finset.sum_apply, Fin.sum_univ_succ, h0]
    simp [h1]

theorem prod_mvPowerSeries_monomial {ι : Type} (t : Finset ι) (m : ι → (Fin 2 →₀ ℕ)) (a : ι → K) :
    ∏ s ∈ t, MvPowerSeries.monomial (m s) (a s) = MvPowerSeries.monomial (∑ s ∈ t, m s) (∏ s ∈ t, a s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [MvPowerSeries.monomial_zero_eq_C_apply]
  | insert b t hb ih =>
    rw [Finset.prod_insert hb, ih, MvPowerSeries.monomial_mul_monomial, Finset.sum_insert hb, Finset.prod_insert hb]

theorem co_levelLeafSeriesToPlane (c : Fin S.g → K) (f : S.PS) (i j : ℕ) :
    co (leafSeriesToPlane S c f) i j = ∑ d ∈ (Finset.univ.finsuppAntidiag (i + j)).filter (fun d => d 0 = i),
      MvPowerSeries.coeff d f * ∏ s, c s ^ d s := by
  classical
  rw [leafSeriesToPlane_apply, planeCoeff_twoVariableSeriesEquivPlane, MvPowerSeries.coeff_subst (sub_has S c)]
  have hprod : ∀ d : Fin S.g →₀ ℕ, (d.prod fun s k => leafPlaneSubst S c s ^ k) =
      MvPowerSeries.monomial (planeMonomialExponent S d) (∏ s, c s ^ d s) := by
    intro d
    rw [Finsupp.prod_fintype _ _ (fun s => by simp)]
    simp_rw [leafPlaneSubst_pow]
    rw [prod_mvPowerSeries_monomial]
    rfl
  simp_rw [hprod, MvPowerSeries.coeff_monomial]
  have key : ∀ d : Fin S.g →₀ ℕ, (Finsupp.single 0 i + Finsupp.single 1 j = planeMonomialExponent S d) ↔
      d ∈ (Finset.univ.finsuppAntidiag (i + j)).filter (fun d => d 0 = i) := by
    intro d
    obtain ⟨h0, h1⟩ := planeMonomialExponent_apply S d
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag, Fin.sum_univ_succ, Finsupp.ext_iff, Fin.forall_fin_two, h0, h1]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    simp only [Fin.isValue, if_true, show ((0 : Fin 2) = 1) = False from by decide,
      show ((1 : Fin 2) = 0) = False from by decide, if_false, add_zero, zero_add]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨⟨by omega, Finset.subset_univ _⟩, ha.symm⟩
    · rintro ⟨⟨ha, -⟩, hb⟩
      exact ⟨hb.symm, by omega⟩
  rw [finsum_eq_sum_of_support_subset _ (s := (Finset.univ.finsuppAntidiag (i + j)).filter (fun d => d 0 = i))]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [if_pos ((key d).2 hd), smul_eq_mul]
  · intro d hd
    by_contra h
    exact hd (by simp only [if_neg (mt (key d).1 h), smul_zero])
end Gen

end
end AbsoluteGrothendieck.ConstantClassPlane.Rho
