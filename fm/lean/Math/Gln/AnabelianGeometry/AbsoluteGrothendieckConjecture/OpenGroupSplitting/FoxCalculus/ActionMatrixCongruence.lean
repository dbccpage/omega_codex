import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrixMultiplicative

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {V : Subgroup F} {h : ℕ} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]}

theorem exists_open_openActionMatrixEntry_congr (hA : isJointlyContinuousAction p H0 F ρ) (hP : Pair p ρ V act ab) (n : ℕ) :
    ∃ Hz : Subgroup (padicInertiaSubgroup p), IsOpen (Hz : Set (padicInertiaSubgroup p)) ∧ Hz ≤ act.G ∧
      ∀ σ ∈ Hz, isOneModPow p n (inertiaCyclotomicCharVal p σ) ∧
        ∀ i j, (p : ℤ_[p]) ^ n ∣ openActionMatrixEntry p act σ i j - if i = j then 1 else 0 := by
  choose v hv hab using fun i : Fin h => hP.2.2.2.1 (Pi.single i 1)
  set S : Set H0 := {σ | (σ : padicInertiaSubgroup p) ∈ act.G} with hSd
  have hS : IsOpen S := act.G_open.preimage continuous_subtype_val
  set r : ℝ := (p : ℝ) ^ (-(n : ℤ)) with hr
  have hr0 : 0 < r := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  set U : Set H0 := S ∩ ⋂ ij : Fin h × Fin h, S ∩
    (fun σ : H0 => ab (ρ σ (v ij.1)) ij.2) ⁻¹' Metric.ball (ab (v ij.1) ij.2) r with hUd
  have hU : IsOpen U := by
    refine hS.inter (isOpen_iInter_of_finite fun ij => ?_)
    refine ContinuousOn.isOpen_inter_preimage ?_ hS Metric.isOpen_ball
    have hc : Continuous fun σ : H0 => ρ σ (v ij.1) :=
      hA.comp (continuous_id.prodMk continuous_const)
    exact (hP.2.2.1 ij.2).1.comp hc.continuousOn fun σ hσ => (hP.2.1 σ hσ _).2 (hv ij.1)
  have h1 : (1 : H0) ∈ U := by
    refine ⟨act.G.one_mem, Set.mem_iInter.2 fun ij => ⟨act.G.one_mem, ?_⟩⟩
    show ab (ρ 1 (v ij.1)) ij.2 ∈ Metric.ball (ab (v ij.1) ij.2) r
    rw [map_one, MulAut.one_apply]
    exact Metric.mem_ball_self hr0
  obtain ⟨H, hHo, hH0, hHU⟩ :=
    AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction.exists_openSubgroup_inertia_subset p (Subgroup.isOpen_mono hP.1 act.G_open) U hU h1
  have hG : ∀ σ ∈ H, σ ∈ act.G := fun σ hσ => (hHU ⟨σ, hH0 hσ⟩ hσ).1
  refine ⟨H ⊓ AbsoluteGrothendieck.SenOperatorRankOne.A.chiCongruenceSubgroup p n, ?_, fun σ hσ => hG σ hσ.1, fun σ hσ => ⟨hσ.2, fun i j => ?_⟩⟩
  · rw [Subgroup.coe_inf]
    exact hHo.inter (AbsoluteGrothendieck.SenOperatorRankOne.A.gam_open p n)
  have hm := (Set.mem_iInter.1 (hHU ⟨σ, hH0 hσ.1⟩ hσ.1).2 (i, j)).2
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hm
  rw [mat_ab hP (hG σ hσ.1) (hv i) (hab i) j, ← pi_single_one_apply_ite, ← hab i,
    ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact hm.le

end
end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
