import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.DualityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.Duality.LocallyConstantPrescribedDifferences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DifferenceEquations.MagnusUltrametricBound

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.JetDuality₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {R : ℕ}

theorem exists_norm_pow_smul_le (a : ℂ_[p]) {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, ‖(p ^ k) • a‖ ≤ ε := by
  have hn : ‖(p : ℂ_[p])‖ < 1 := by
    have h1 : (p : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] p := by simp
    rw [h1, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have h := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).mul_const a).norm
  rw [zero_mul, norm_zero] at h
  obtain ⟨k, hk⟩ := (h.eventually (ge_mem_nhds hε)).exists
  exact ⟨k, by simpa using hk⟩

theorem exists_continuous_approx_differences {b : Fin R → (⊤ : Subgroup F)} (hP : ProP p F) (hF : IsFreeProPBasis p ⊤ R b)
    (m : Fin R → F → ℂ_[p]) (hm : ∀ r, Continuous (m r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : C(F, ℂ_[p]), h 1 = 0 ∧ ∀ r w, ‖h (w * b r) - h w - m r w‖ ≤ ε := by
  let B : OpenAddSubgroup ℂ_[p] := IsUltrametricDist.closedBall_openAddSubgroup ℂ_[p] hε
  have hB : ∀ a : ℂ_[p], a ∈ B.toAddSubgroup ↔ ‖a‖ ≤ ε := fun a => mem_closedBall_zero_iff
  have hD : IsPGroup p (Multiplicative (ℂ_[p] ⧸ B.toAddSubgroup)) := fun q => by
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective q.toAdd
    obtain ⟨k, hk⟩ := exists_norm_pow_smul_le a hε
    refine ⟨k, ?_⟩
    have h1 : (p ^ k) • q.toAdd = 0 := by
      rw [← ha, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact (hB _).2 hk
    exact h1
  have := QuotientAddGroup.discreteTopology B.isOpen
  obtain ⟨h, hh, hb⟩ := exists_locallyConstant_prescribed_differences hP hF hD (fun r w => Multiplicative.ofAdd (m r w : ℂ_[p] ⧸ B.toAddSubgroup))
    fun r => (((IsLocallyConstant.iff_continuous _).2 (QuotientAddGroup.continuous_mk.comp (hm r))).comp
      Multiplicative.ofAdd)
  have hc : Continuous fun w => (h w).toAdd.out := (hh.comp fun q => q.toAdd.out).continuous
  refine ⟨⟨fun w => (h w).toAdd.out - (h 1).toAdd.out, hc.sub continuous_const⟩, sub_self _, fun r w => ?_⟩
  rw [← hB, ← QuotientAddGroup.eq_zero_iff]
  simp [hb]

theorem continuousPrescribedDifferences_holds : PrescribedDifferencesExist p := by
  intro F _ _ _ _ _ _ R b hP hF m hm
  choose h h1 hh using fun n : ℕ => exists_continuous_approx_differences hP hF m hm (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have hcs : CauchySeq h := by
    refine cauchySeq_of_le_tendsto_0' _ (fun n k hnk => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have h0 : (0 : ℝ) ≤ 1 / (n + 1) := Nat.one_div_pos_of_nat.le
    refine (ContinuousMap.dist_le h0).2 fun w => ?_
    rw [dist_eq_norm]
    refine DifferenceEquations.int_bound p (b := b) (fun w => h n w - h k w)
      (fun r w => (h n (w * b r) - h n w - m r w) + -(h k (w * b r) - h k w - m r w)) (by fun_prop)
      (by simp [h1]) (fun r v => by ring) (MagnusCoordinates.eq_univ_of_isClosed_of_mul_right_mem p hP hF) _ h0 (fun r v => ?_) w
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hh n r v) ?_)
    rw [norm_neg]
    exact (hh k r v).trans (Nat.one_div_le_one_div hnk)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcs
  have hv : ∀ w, Tendsto (fun n => h n w) atTop (𝓝 (g w)) := fun w =>
    ((continuous_eval_const w).tendsto g).comp hg
  refine ⟨g, g.continuous, tendsto_nhds_unique (hv 1) (by simp [h1]), fun r w => ?_⟩
  have e := le_of_tendsto_of_tendsto' (((hv (w * b r)).sub (hv w)).sub_const (m r w)).norm
    tendsto_one_div_add_atTop_nhds_zero_nat fun n => hh n r w
  exact sub_eq_zero.1 (norm_le_zero_iff.1 e)

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.JetDuality₂
