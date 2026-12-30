import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.SenOperatorTrace.HaarDistribution
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.ConditionalTheorem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.SenOperatorTrace.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def HaarDistributionOpenSubgroupHypothesis : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (Ha : Dist p F) (V : Subgroup F), gt_IsHaar p Ha → IsOpen (V : Set F) → HasIntegralCharacterTransform p Ha V

variable {p} in
theorem haarDistributionOpenSubgroupHypothesis_holds : HaarDistributionOpenSubgroupHypothesis p := by
  classical
  intro F _ _ _ _ _ _ Ha V hH ho ψ ⟨z0, z1, zm⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (ho.inter (ψ.isLocallyConstant.isOpen_fiber 1)) ⟨V.one_mem, z1⟩
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := Fintype.ofFinite (F ⧸ N.toSubgroup)
  have := QuotientGroup.discreteTopology N.isOpen
  have ml : ∀ v ∈ V, ∀ x, ψ (v * x) = ψ v * ψ x := fun v m x => by
    by_cases h : x ∈ V
    · exact zm v m x h
    · rw [z0 x h, z0 _ (mt (V.mul_mem_cancel_left m).1 h), mul_zero]
  have ou : ∀ x : F, ψ (x : F ⧸ N.toSubgroup).out = ψ x := fun x => by
    obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul N.toSubgroup x
    have m := hN (N.isNormal'.conj_mem _ n.2 x)
    rw [e, show x * n = x * n * x⁻¹ * x by group, ml _ m.1, show ψ _ = 1 from m.2, one_mul]
  let i : F ⧸ N.toSubgroup → LocallyConstant F ℂ_[p] := fun q => ⟨fun x => if q = x then 1 else 0,
    (IsLocallyConstant.of_discrete fun r : F ⧸ N.toSubgroup => if q = r then (1 : ℂ_[p]) else 0).comp_continuous QuotientGroup.continuous_mk⟩
  have e : Ha ψ = (∑ q : F ⧸ N.toSubgroup, ψ q.out) * (N.toSubgroup.index : ℂ_[p])⁻¹ := by
    have : ψ = ∑ q : F ⧸ N.toSubgroup, ψ q.out • i q := LocallyConstant.ext fun x => by
      refine Eq.trans ?_ (map_sum (LocallyConstant.evalₗ ℂ_[p] x) _ _).symm
      simp [i, ou]
    conv_lhs => rw [this]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have w : ∀ x : F, q.out⁻¹ * x ∈ N.toSubgroup ↔ q = x := fun x => by rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    rw [map_smul, smul_eq_mul, hH _ N.isNormal' N.isOpen q.out (i q) fun x => ⟨fun m => if_pos ((w x).1 m), fun m => if_neg (mt (w x).2 m)⟩]
  by_cases h : ∀ v ∈ V, ψ v = 1
  · refine ⟨1, ?_⟩
    have le : (QuotientGroup.mk' N.toSubgroup).ker ≤ V := by rw [QuotientGroup.ker_mk']; exact fun x m => (hN m).1
    have c := (V.map (QuotientGroup.mk' N.toSubgroup)).index_mul_card
    rw [V.index_map_eq (QuotientGroup.mk'_surjective _) le] at c
    have s : ∑ q : F ⧸ N.toSubgroup, ψ q.out = Nat.card (V.map (QuotientGroup.mk' N.toSubgroup)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with m
      · obtain ⟨v, m, rfl⟩ := m
        exact (ou v).trans (h v m)
      · exact z0 _ fun u => m ⟨_, u, QuotientGroup.out_eq' q⟩
    rw [e, s, ← mul_assoc, ← Nat.cast_mul, c, PadicInt.coe_one, map_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  push Not at h
  obtain ⟨v, m, n⟩ := h
  have s : ∑ q : F ⧸ N.toSubgroup, ψ q.out = ψ v * ∑ q : F ⧸ N.toSubgroup, ψ q.out := by
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft (v : F ⧸ N.toSubgroup))]
    exact Finset.sum_congr rfl fun q _ => by rw [← ml v m, ← ou (v * q.out), QuotientGroup.mk_mul, QuotientGroup.out_eq']; rfl
  exact ⟨0, by rw [e, (mul_left_eq_self₀.1 s.symm).resolve_left n]; simp⟩

theorem gt_haar_atEveryPrime (hLef : LefschetzTraceEqTwo p) : existsHaarDistributionAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ hG
  have hTH := AbsoluteGrothendieck.SenOperatorClosedSurface.Final.surfaceSenOperatorExists_holds_atEveryPrime p
  obtain ⟨Q₀, hQ₀⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.SenOperatorMoments.momentDistributionExists_of_senOperator_atEveryPrime p hTH H0 F ρ hG 0
  set D : ℂ_[p] := (Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F)) : ℂ_[p]) - 2 with hD
  have hap : ∀ f, ((2 : ℂ_[p])⁻¹ • (Q₀ - D • gt_delta p F)) f = (2 : ℂ_[p])⁻¹ * (Q₀ f - D * f 1) := by
    intro f
    rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, gt_delta_apply,
      smul_eq_mul, smul_eq_mul]
  have h2 : (2 : ℂ_[p]) ≠ 0 := two_ne_zero
  refine (fun hH : gt_IsHaar p ((2 : ℂ_[p])⁻¹ • (Q₀ - D • gt_delta p F)) => ⟨_, hH, ?_, fun V hV => ⟨haarDistributionOpenSubgroupHypothesis_holds F _ V hH hV, fun σ => ?_⟩⟩) ?_
  · intro N hn hN d f hf
    rw [hap, hQ₀ N hn hN d f hf]
    obtain ⟨hfd, -, -, -, hC⟩ := hTH H0 F ρ hG N hn hN
    obtain ⟨⟨c, hc⟩, huc, -⟩ := hC d
    unfold cosetMoment
    rw [pow_zero, one_mul, AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTheorem.conjOp_eq p N d c hc huc]
    have hi : (N.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (AbsoluteGrothendieck.SecondMomentModules.index_ne_zero_of_isOpen₂ N hN)
    by_cases hd : d ∈ N
    · have hf1 : f 1 = 1 := (hf 1).1 (by
        show d⁻¹ * 1 ∈ N
        rw [mul_one]
        exact N.inv_mem hd)
      rw [AbsoluteGrothendieck.SenOperatorClosedSurface.SenOperatorMoments.surface_conjPullback_eq_one_of_mem p N d hd c hc, LinearMap.trace_one, hf1]
      have hrh := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.riemannHurwitzSurfaceGroup_holds p F hG.2.2.1 hG.2.2.2.1 N hn hN
      have hrh' : (Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p N) : ℂ_[p]) + 2 * N.index =
          2 + N.index * Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F)) := by exact_mod_cast hrh
      have hfN : (Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p N) : ℂ_[p]) = 2 + N.index * D := by
        rw [hD]
        linear_combination hrh'
      rw [hfN]
      field_simp
      ring
    · have hf1 : f 1 = 0 := (hf 1).2 (by
        show ¬ d⁻¹ * 1 ∈ N
        rw [mul_one]
        intro h
        exact hd (by simpa using N.inv_mem h))
      rw [hLef F hG.2.2.1 hG.2.2.2.1 N hn hN d c hd hc, hf1]
      field_simp
      ring
  · intro g0 f1 g1 hfg
    rw [hap, hap, AbsoluteGrothendieck.SenOperatorClosedSurface.SenOperatorMoments.inv_main_atEveryPrime p hTH H0 F ρ hG 0 Q₀ hQ₀ g0 f1 g1 hfg, hfg 1]
    simp
  · intro i n b ψ ψ' hk hψ hψn hb hbχ hψ'
    rw [hap, hap, AbsoluteGrothendieck.SenOperatorClosedSurface.Final.surfaceCyclotomicEquivariance_holds_atEveryPrime p H0 F ρ hG 0 Q₀ hQ₀ σ V hV i n b ψ ψ' hk hψ hψn hb hbχ hψ']
    have hpw : (ψ ^ b) 1 = ψ 1 ^ b := rfl
    rw [hψ' 1, map_one, hpw, hψ.2.1, one_pow]

end

end AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace
