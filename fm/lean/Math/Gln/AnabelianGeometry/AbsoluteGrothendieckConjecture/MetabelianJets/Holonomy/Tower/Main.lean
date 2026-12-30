import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.Tower.Successor
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.TM.HolonomyTower.Tow
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.TM.HolonomyTower.Lat
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tw_succ (X : AbsoluteGrothendieck.TM.Ctx p) (V : Subgroup X.F) (i : ℕ) : tow p X.ρ V (i + 1) = nxt p X.ρ (tow p X.ρ V i) :=
  Function.iterate_succ_apply' _ _ _

theorem tw_add (X : AbsoluteGrothendieck.TM.Ctx p) (V : Subgroup X.F) (i j : ℕ) :
    tow p X.ρ (tow p X.ρ V j) i = tow p X.ρ V (i + j) := (Function.iterate_add_apply _ _ _ _).symm

theorem tw_anti (X : AbsoluteGrothendieck.TM.Ctx p) (V : Subgroup X.F) : Antitone (tow p X.ρ V) :=
  antitone_nat_of_succ_le fun i => by rw [tw_succ]; exact tw_le X _

theorem isOpen_tower_subgroup (hE : AbsoluteGrothendieck.TM.MetabelianModulesExist p) (X : AbsoluteGrothendieck.TM.Ctx p) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) (i : ℕ) :
    IsOpen (tow p X.ρ V i : Set X.F) := by
  induction i with
  | zero => exact hV
  | succ i ih => rw [tw_succ]; exact tw_open hE X _ ih

theorem pow_prime_pow_mem_tower_subgroup (X : AbsoluteGrothendieck.TM.Ctx p) (V : Subgroup X.F) {y : X.F} (hy : y ∈ V) (i : ℕ) :
    y ^ p ^ i ∈ tow p X.ρ V i := by
  induction i with
  | zero => rw [pow_zero, pow_one]; exact hy
  | succ i ih => rw [tw_succ, pow_succ, pow_mul]; exact pow_prime_mem_tower_successor X _ ih

theorem tw_cpt (hE : AbsoluteGrothendieck.TM.MetabelianModulesExist p) (X : AbsoluteGrothendieck.TM.Ctx p) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) (O : Set X.F)
    (hO : IsOpen O) (h : ∀ y ∈ TowerIntersection p X.ρ V, y ∈ O) : ∃ j, ∀ y ∈ tow p X.ρ V j, y ∈ O := by
  obtain ⟨j, hj⟩ := CompatibilityTheory.exists_subset_nhds_of_compactSpace (V := fun i => (tow p X.ρ V i : Set X.F))
    (fun a b => ⟨max a b, fun _ hx => tw_anti X V (le_max_left a b) hx,
      fun _ hx => tw_anti X V (le_max_right a b) hx⟩)
    (fun i => Subgroup.isClosed_of_isOpen _ (isOpen_tower_subgroup hE X V hV i)) (U := O)
    fun x hx => hO.mem_nhds (h x (Subgroup.mem_iInf.2 (Set.mem_iInter.1 hx)))
  exact ⟨j, fun y hy => hj hy⟩

theorem tw_main (p : ℕ) [Fact p.Prime] : ReductionToTower p := by
  intro hE X hN
  unfold NoNeg at hN
  push Not at hN
  obtain ⟨V0, U, hV0, hU, hNU, hUV, k, φ, hk, hφ, h0, hne⟩ := hN
  obtain ⟨ζ, hζ, e⟩ := exists_isWeightHomOn_of_mem_weightHom hφ
  obtain ⟨j, hj⟩ := tw_cpt hE X V0 hV0 U hU hNU
  have hV := isOpen_tower_subgroup hE X V0 hV0 j
  have hζ' : isWeightHomOn X (tow p X.ρ V0 j) k ζ := lt_res hζ hj
  obtain ⟨H, hH, hle, hs⟩ := lt_nhds X ((eventually_act_preserves_open_subgroup hE X _ hV).and hζ'.2.2)
  have hb : -(((-k).toNat : ℕ) : ℤ) = k := by omega
  refine ⟨⟨tow p X.ρ V0 j, (-k).toNat, by omega, ζ, H.subgroupOf X.H0, ⟨H, hH, hle, fun _ => Iff.rfl⟩,
    ⟨continuousOn_iff_continuous_domRestrict.1 hζ'.1, fun x y => hζ'.2.1 x x.2 y y.2⟩,
    fun σ hσ v hv => ?_, ?_, isOpen_tower_subgroup hE X _ hV, fun i => tw_anti X _ (Nat.le_succ i), fun i v hv σ hσ => ?_,
    fun i y hy => ?_, fun i y h => ?_, fun ε hε => ?_⟩⟩
  · rw [hb]
    exact (hs σ hσ).2 v hv ((hs σ hσ).1 v hv)
  · obtain ⟨u, hu⟩ := Function.ne_iff.1 hne
    refine ⟨_, pow_prime_pow_mem_tower_subgroup X V0 (hUV u.2) j, ?_⟩
    rw [lt_pow hζ.2.1 u.2, ← e]
    exact mul_ne_zero (by exact_mod_cast pow_ne_zero j (Fact.out : p.Prime).ne_zero) hu
  · induction i with
    | zero =>
      intro y
      show v * X.ρ σ y * v⁻¹ ∈ tow p X.ρ V0 j ↔ y ∈ tow p X.ρ V0 j
      rw [Subgroup.mul_mem_cancel_right _ (Subgroup.inv_mem _ hv), Subgroup.mul_mem_cancel_left _ hv]
      refine ⟨fun h => ?_, (hs σ hσ).1 y⟩
      simpa using (hs σ⁻¹ (H.inv_mem hσ)).1 _ h
    | succ i ih => rw [tw_succ]; exact tw_step hE X _ (isOpen_tower_subgroup hE X _ hV i) v σ ih
  · rw [tw_succ]; exact pow_prime_mem_tower_successor X _ hy
  · rw [tw_succ]; exact tw_ker X _ y h
  · obtain ⟨i0, hi⟩ := tw_cpt hE X V0 hV0 ((U : Set X.F) ∩ ζ ⁻¹' Metric.ball 0 ε)
      (hζ.1.isOpen_inter_preimage hU Metric.isOpen_ball) fun y hy => ⟨hNU hy, by
        have := h0 ⟨y, hNU hy⟩ hy
        rw [e] at this
        simpa [this] using hε⟩
    refine ⟨i0, fun i hi' y hy => ?_⟩
    rw [tw_add] at hy
    simpa using (mem_ball_zero_iff.1 (hi y (tw_anti X V0 (by omega) hy)).2).le

end
end AbsoluteGrothendieck.TM.HolonomyTower.Tow
