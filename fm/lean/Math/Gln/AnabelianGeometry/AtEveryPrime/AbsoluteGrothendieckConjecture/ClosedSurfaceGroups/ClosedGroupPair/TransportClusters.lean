import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupPair.TransportClusters
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupPair.SplittingComparison
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupPair.TransportLatticeError

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_near_add_beta_pow_smul_atEveryPrime (hCL : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z')
    (μ : ℝ) (hS : z.Sep s.k μ) (y : z'.G.CC) (c : z.G.CC) (hc : z.Cl c) (hy : ‖y - s.φ c‖ ≤ μ) :
    ∃ a : M.B, s.Near y (c + z.β ((p : ℤ_[p]) ^ s.k • a)) := by
  have hφ : Continuous s.φ := (AddMonoidHomClass.isometry_of_norm s.φ s.φ_norm).continuous
  have hf : Continuous fun a : M.B => ‖y - s.φ (c + z.β ((p : ℤ_[p]) ^ s.k • a))‖ :=
    (continuous_const.sub (hφ.comp (continuous_const.add
      ((closedPoint_continuous_beta_atEveryPrime z).comp (continuous_const_smul _))))).norm
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  have ha' : ∀ b : M.B, ‖y - s.φ (c + z.β ((p : ℤ_[p]) ^ s.k • a))‖ ≤
      ‖y - s.φ (c + z.β ((p : ℤ_[p]) ^ s.k • b))‖ := fun b => ha (Set.mem_univ b)
  refine ⟨a, ?_, fun κ hκ => ?_⟩
  · have h := (((hCL X M z).2.2.2.2.2.2.1 c).2.2.2.1 (c + z.β ((p : ℤ_[p]) ^ s.k • a)) ⟨_, rfl⟩).1
    unfold PtAtEveryPrime.Cl at hc ⊢
    rwa [h]
  · by_cases h : ‖y - s.φ κ‖ ≤ μ
    · have h1 : ‖c - κ‖ ≤ μ := by
        rw [← s.φ_norm, map_sub, show s.φ c - s.φ κ = -(y - s.φ c) + (y - s.φ κ) by ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_neg]) h)
      obtain ⟨b, rfl⟩ := hS c κ hc hκ h1
      exact ha' b
    · have h0 := ha' 0
      rw [smul_zero, closedPoint_beta_zero_atEveryPrime, add_zero] at h0
      exact h0.trans (hy.trans (not_le.1 h).le)

theorem exists_symmetry_map_pow_smul_eq_atEveryPrime {X : CtxAtEveryPrime p} {M M' M1 M1' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} {z1 : PtAtEveryPrime M1} {z1' : PtAtEveryPrime M1'}
    (s : StepAtEveryPrime z z') (s1 : StepAtEveryPrime z1 z1') (y : SymAtEveryPrime M M1) (y' : SymAtEveryPrime M' M1') (hφ : ∀ v ∈ M'.V, y'.φ v = y.φ v)
    (a : M.B) : ∃ b : M1.B, y.q ((p : ℤ_[p]) ^ s.k • a) = (p : ℤ_[p]) ^ s1.k • b := by
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
  obtain ⟨w, hw, e⟩ := hP.2.2.2.1 ((p : ℤ_[p]) ^ s.k • a)
  have hw' : w ∈ M'.V := (s.hV w).2 ⟨hw, fun i => ⟨a i, by rw [e]; rfl⟩⟩
  choose b hb using ((s1.hV _).1 (y'.bij.mapsTo hw')).2
  refine ⟨b, funext fun i => ?_⟩
  rw [← e, ← y.hq w hw, ← hφ w hw', hb i]
  rfl

theorem transport_map_cluster_atEveryPrime (hEx : ClosedGroupDataExistAtEveryPrime p) (hCL : ClassesOfPointAtEveryPrime p) (hSt : StepPropertiesAtEveryPrime p) (hTR : TransportPreservesMultiplicityAtEveryPrime p) {X : CtxAtEveryPrime p}
    {M M' M1 M1' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} {z1 : PtAtEveryPrime M1} {z1' : PtAtEveryPrime M1'} (s : StepAtEveryPrime z z')
    (s1 : StepAtEveryPrime z1 z1') : ∀ᶠ n in atTop, ∀ (t : TrAtEveryPrime z z1) (t' : TrAtEveryPrime (s.pt n) (s1.pt n)) (v : X.F),
      t'.y.Conj v → (s.scale n).Compat (s1.scale n) t t' → ∀ x' κ, (s.pt n).Cl x' →
      (s.scale n).Clu x' κ → (s1.scale n).Clu (t'.map x') (t.map κ) := by
  obtain ⟨⟨μ0, hμ0, hS0⟩, ⟨C, hF⟩, -⟩ := hSt X M M' z z' s
  obtain ⟨⟨μ1, hμ1, hS1⟩, -⟩ := hSt X M1 M1' z1 z1' s1
  have hμ : 0 < min μ0 μ1 := lt_min hμ0 hμ1
  have hS0' : z.Sep s.k (min μ0 μ1) := fun a b ha hb h => hS0 a b ha hb (h.trans (min_le_left _ _))
  have hS1' : z1.Sep s1.k (min μ0 μ1) := fun a b ha hb h => hS1 a b ha hb (h.trans (min_le_right _ _))
  filter_upwards [hF _ hμ hS0', eventually_norm_added_component_le_atEveryPrime (M1' := M1') hEx s _ hμ] with n hn hsm t t' v hv hC x' κ hx' hκ
  obtain ⟨κ0, a, hN, rfl⟩ := hκ
  obtain ⟨κ2, hN2, hd⟩ := hn.2.2.2.1 x' hx'
  have herr := norm_transport_map_sub_step_le_atEveryPrime (s.scale n) (s1.scale n) t t' hC hv.1 _ hμ.le x' κ0 ((hN.2 κ2 hN2.1).trans hd)
    (hsm _ t' v hv)
  have hcl : z1.Cl (t.map κ0) := by
    have h := hN.1
    unfold PtAtEveryPrime.Cl at h ⊢
    rwa [(hTR X X M M1 z z1 t κ0).1]
  obtain ⟨a1, ha1⟩ := exists_near_add_beta_pow_smul_atEveryPrime hCL (s1.scale n) _ hS1' _ _ hcl herr
  obtain ⟨b, hb⟩ := exists_symmetry_map_pow_smul_eq_atEveryPrime (s.scale n) (s1.scale n) t.y t'.y hC.2.1 a
  refine ⟨_, b - a1, ha1, ?_⟩
  rw [transport_map_add_beta_atEveryPrime, hb, add_assoc, ← closedPoint_beta_add_atEveryPrime, ← smul_add, add_sub_cancel]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.TransportRankOne.Pair

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem transports_and_pairs_exist_of_inputs_atEveryPrime : Pair_Of_atEveryPrime p := fun hEx hEm hCL hSt hH1 hTR =>
  ⟨fun X X1 M M1 z z1 y N hL => exists_transport_of_latticeMatrix_atEveryPrime hEx hEm hH1 X X1 M M1 z z1 y N hL,
    fun X M => ⟨fun v hF hN => exists_symmetry_conj_of_normalises_atEveryPrime p X M v hF hN, fun A v σ hF hN => exists_arithmetic_symmetry_atEveryPrime X M A v σ hF hN,
      fun z => ⟨fun v hv δ => exists_inner_self_transport_atEveryPrime p X M z v hv δ, fun _ _ _ _ _ _ s s1 =>
        ⟨fun t y' N' hσ hφ hL hB => exists_compatible_transport_lift_atEveryPrime hEx hEm hH1 s s1 t y' N' hσ hφ hL hB,
          fun y' N' n hL hB => lat_step_pt_atEveryPrime p s s1 y' N' n hL hB, transport_map_cluster_atEveryPrime hEx hCL hSt hTR s s1⟩⟩⟩⟩

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.TransportRankOne.Pair

end
