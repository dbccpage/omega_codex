import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.SeriesIsometry.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.ActionDerivative.ExponentDerivative

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem coeff_mul_congr_of_coeff_le (A B B' : MvPowerSeries (Fin 1) ℂ_[p]) (M : ℕ)
    (h : ∀ b ≤ M, coeff (Finsupp.single 0 b) B = coeff (Finsupp.single 0 b) B') :
    coeff (Finsupp.single 0 M) (A * B) = coeff (Finsupp.single 0 M) (A * B') := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have hle : q.2 0 ≤ M := by
    have := congrArg (fun f => f 0) hq
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    omega
  rw [finOne_eq_single q.2, h (q.2 0) hle]

theorem coeff_mul_pow_eq_zero_of_lt (A P : MvPowerSeries (Fin 1) ℂ_[p]) (hP : constantCoeff P = 0)
    (M k : ℕ) (hk : M < k) : coeff (Finsupp.single 0 M) (A * P ^ k) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have hle : q.2 0 ≤ M := by
    have := congrArg (fun f => f 0) hq
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    omega
  rw [finOne_eq_single q.2, AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative.coeff_single_pow_eq_zero_of_lt hP k (q.2 0) (by omega), mul_zero]

theorem coeff_subst_eq_coeff_trunc_sum (P g : MvPowerSeries (Fin 1) ℂ_[p]) (hP : constantCoeff P = 0)
    (M b : ℕ) (hb : b ≤ M) :
    coeff (Finsupp.single 0 b) (subst (fun _ : Fin 1 => P) g) =
      coeff (Finsupp.single 0 b)
        (∑ k ∈ Finset.range (M + 1), C (coeff (Finsupp.single 0 k) g) * P ^ k) := by
  rw [AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative.coeff_single_subst_eq_sum_range hP, map_sum]
  simp_rw [coeff_C_mul]
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k hk hk' => ?_
  rw [Finset.mem_range] at hk'
  rw [AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative.coeff_single_pow_eq_zero_of_lt hP k b (by omega), mul_zero]

theorem act_eq_subst_map (hp3 : 3 ≤ p) (σ : padicInertiaSubgroup p) (f : MvPowerSeries (Fin 1) ℂ_[p]) :
    (multFormalGroupFunctions p hp3).act σ f = (subst (fun _ : Fin 1 =>
      (padicBinomialSeries₂ (rankOneBaseCp p).ι (cyclotomicCharValue p σ) - 1 : MvPowerSeries (Fin 1) ℂ_[p]))
      (map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) f) :
        MvPowerSeries (Fin 1) ℂ_[p]) := by
  show AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.formalActionOnSeries (AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p) σ f = _
  exact AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.formalActionOnSeries_apply _ σ f

theorem seqToPowerSeries_equivariant (hp3 : 3 ≤ p) {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (c : ℂ_[p]) (hc : c ≠ 0) (σ : padicInertiaSubgroup p) (v : Fin R × ℕ → ℂ_[p]) :
    senSemilinearAction p hp3 U σ (seqToPowerSeries p c v) = seqToPowerSeries p c (semilinearMatrixAction p (fun τ =>
      substitutionMatrix₂ c (τ • c) ((U τ).map (MvPowerSeries.map (rankOneBaseCp p).ι))
        (padicBinomialSeries₂ (rankOneBaseCp p).ι (cyclotomicCharValue p τ) - 1)) σ v) := by
  set P : MvPowerSeries (Fin 1) ℂ_[p] := padicBinomialSeries₂ (rankOneBaseCp p).ι (cyclotomicCharValue p σ) - 1 with hPdef
  have hP : constantCoeff P = 0 := by rw [hPdef, map_sub, constantCoeff_padicBinomialSeries, map_one, sub_self]
  funext i
  refine MvPowerSeries.ext (fun m : Fin 1 →₀ ℕ => ?_)
  rw [finOne_eq_single m]
  set M := m 0
  have hR : semilinearMatrixAction p (fun τ =>
      substitutionMatrix₂ c (τ • c) ((U τ).map (MvPowerSeries.map (rankOneBaseCp p).ι))
        (padicBinomialSeries₂ (rankOneBaseCp p).ι (cyclotomicCharValue p τ) - 1)) σ v (i, M) * (c ^ M)⁻¹ =
      ∑ j, ∑ k ∈ Finset.range (M + 1), σ • v (j, k) * ((σ • c) ^ k)⁻¹ *
        coeff (Finsupp.single 0 M) (MvPowerSeries.map (rankOneBaseCp p).ι (U σ i j) * P ^ k) := by
    unfold semilinearMatrixAction substitutionMatrix₂
    rw [tsum_eq_sum (s := Finset.univ ×ˢ Finset.range (M + 1))]
    · rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e : MvPowerSeries.map (rankOneBaseCp p).ι (U σ i j) * C ((σ • c) ^ k)⁻¹ * P ^ k = C ((σ • c) ^ k)⁻¹ * (MvPowerSeries.map (rankOneBaseCp p).ι (U σ i j) * P ^ k) := by ring
      simp only [Finsupp.single_eq_same]
      rw [show ((U σ).map (MvPowerSeries.map (rankOneBaseCp p).ι)) i j = MvPowerSeries.map (rankOneBaseCp p).ι (U σ i j) from rfl, e, coeff_C_mul]
      field_simp
    · rintro ⟨j, k⟩ hjk
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and, not_lt] at hjk
      simp only [Finsupp.single_eq_same]
      have e : MvPowerSeries.map (rankOneBaseCp p).ι (U σ i j) * C ((σ • c) ^ k)⁻¹ * P ^ k = C ((σ • c) ^ k)⁻¹ * (MvPowerSeries.map (rankOneBaseCp p).ι (U σ i j) * P ^ k) := by ring
      rw [show ((U σ).map (MvPowerSeries.map (rankOneBaseCp p).ι)) i j = MvPowerSeries.map (rankOneBaseCp p).ι (U σ i j) from rfl, e, coeff_C_mul,
        coeff_mul_pow_eq_zero_of_lt _ _ hP M k (by omega)]
      simp
  refine Eq.trans ?_ (Eq.trans hR.symm ?_)
  rotate_left
  · show _ = MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) M)
      (seqToPowerSeries p c _ i : MvPowerSeries (Fin 1) ℂ_[p])
    rw [coeff_seqToPowerSeries, Finsupp.single_eq_same]
  show coeff (Finsupp.single (0 : Fin 1) M) (∑ j, @HMul.hMul (MvPowerSeries (Fin 1) ℂ_[p])
    (MvPowerSeries (Fin 1) ℂ_[p]) (MvPowerSeries (Fin 1) ℂ_[p]) _
    (MvPowerSeries.map (rankOneBaseCp p).ι (U σ i j)) ((multFormalGroupFunctions p hp3).act σ (seqToPowerSeries p c v j))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  generalize MvPowerSeries.map (rankOneBaseCp p).ι (U σ i j) = A
  refine Eq.trans (congrArg (fun B : MvPowerSeries (Fin 1) ℂ_[p] =>
    coeff (Finsupp.single (0 : Fin 1) M) (A * B)) (act_eq_subst_map hp3 σ (seqToPowerSeries p c v j))) ?_
  rw [coeff_mul_congr_of_coeff_le A _ _ M fun b hb => coeff_subst_eq_coeff_trunc_sum P _ hP M b hb]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, coeff_C_mul]
  show σ • (v (j, (Finsupp.single (0 : Fin 1) k) 0) * (c ^ (Finsupp.single (0 : Fin 1) k) 0)⁻¹) * _ = _
  rw [Finsupp.single_eq_same]
  change (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (v (j, k) * (c ^ k)⁻¹) * _ = _
  rw [map_mul, map_inv₀, map_pow]
  rfl

theorem seqToPowerSeriesEquivariant_holds : seqToPowerSeriesEquivariant := by
  intro p _ hp3 Cb _ _ _ _ _ _ TD R U vb n h0 h1 σ v _
  exact seqToPowerSeries_equivariant hp3 U (sharpRadiusElement p TD vb n)
    (norm_pos_iff.1 (norm_sharpRadiusElement_pos_lt_one TD vb n h0 h1).1) σ v

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
