import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FixedVectorRelations.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.ClassesAndPoints

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.FixedVectorRelations
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.Ch PowerSeries Matrix

noncomputable section

theorem kernel_of_horizontal_map_atEveryPrime (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.UnramifiedTowerOpen.Ker_Cut_atEveryPrime p := by
  intro X M z r Φ T' hΦ hT w hd hw
  classical
  obtain ⟨⟨x, b, i0, hE, -, h0, h1⟩, -, hβ, -⟩ := W71.classesOfPoint_holds₂_atEveryPrime p X M z
  have hc := ch_cl_of_coordinate_expansion hβ
  refine ⟨(Matrix.of b).det, hE.2.1, ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin M.R → PowerSeries z.G.CC, (Matrix.of b).det • w = ∑ i, f i • b i := by
    refine ⟨w ᵥ* (Matrix.of b).adjugate, ?_⟩
    have e : (w ᵥ* (Matrix.of b).adjugate) ᵥ* Matrix.of b = (Matrix.of b).det • w := by
      rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]
    rw [← e, vecMul_eq_sum]
    rfl
  have hf0 : f i0 = 0 := by
    have h2 := congrArg (dd z.β fun l => M.ab (M.b l)) hf
    rw [dd_series_smul, hd, mul_zero, dd_finset_sum, Finset.sum_eq_single i0
      (fun i _ hi => by rw [dd_series_smul, h1 i hi, mul_zero]) (by simp), dd_series_smul, h0] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_right X_ne_zero
  let b' : Fin M.R → Fin M.R → PowerSeries z.G.CC := fun i => if i = i0 then 0 else b i
  have hb' : ∀ i, b' i ∈ z.K (x i) := fun i => by
    by_cases hi : i = i0
    · simp only [b', if_pos hi]
      exact Submodule.zero_mem _
    · simp only [b', if_neg hi]
      exact (mem_KK_iff_isEig_and_dd_eq_zero hc _ _ _ _).mpr ⟨hE.1.2.2.1 i, h1 i hi⟩
  have hf' : (Matrix.of b).det • w = ∑ i, (f i * es (x i)) • es (-x i) • b' i := by
    rw [hf]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, mul_assoc, ← expSeries_add₅, add_neg_cancel, expSeries_zero₅, mul_one]
    by_cases hi : i = i0
    · rw [hi, hf0, zero_smul, zero_smul]
    · simp only [b', if_neg hi]
  rw [hf']
  refine relation_mem_of_constant_relations T' (fun i => Φ *ᵥ (es (-x i) • b' i)) (fun i => ?_) _ _
    (constant_relation_mem_span_eigensections z.G.io_norm hβ z.T _ Φ hΦ x b' hb') _ ?_
  · rw [← hT]
    congr 1
    funext l
    rw [thetaOperator_smul₂, ((mem_KK_iff_isEig_and_dd_eq_zero hc _ _ _ _).mp (hb' i)).1.2, eigensection_derivative_es]
    simp only [Pi.smul_apply, smul_eq_mul, map_neg]
    ring
  · simp only [← mulVec_smul, ← mulVec_sum]
    rw [← hf', mulVec_smul, hw, smul_zero]

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.FixedVectorRelations
