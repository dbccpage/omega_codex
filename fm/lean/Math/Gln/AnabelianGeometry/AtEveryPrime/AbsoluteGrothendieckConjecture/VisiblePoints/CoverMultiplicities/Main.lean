import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.CoverMultiplicities.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.ClassesOnSublattice
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.CoverMultiplicities.Counting
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.CoverMultiplicities.DepthZeroStep
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.MultiplicityStatements


namespace AbsoluteGrothendieck.W80.Mu
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Eta AbsoluteGrothendieck.W72.Step AbsoluteGrothendieck.W72.Th

noncomputable section

theorem mult80_main_atEveryPrime (p : ℕ) [Fact p.Prime] : W80.CoverMultiplicityReductionAtEveryPrime p := by
  classical
  intro hEx hFun hInd hO _ _ hC hS h0 X MA M M1 z k j hF hV hk hj y
  obtain ⟨π, hπ⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.1 MA hV.le hF
  obtain ⟨zA, s, -, rfl⟩ := (h0 X M MA z π hV hπ).1
  obtain ⟨ab, D, T, D0, T0, hab, hM, hM0⟩ := exists_scaled_isMod_atEveryPrime hEx hV hk s.π hπ
  have hle : M1.V ≤ MA.V := fun v hv => ((hk v).mp hv).1
  have hle0 : M1.V ≤ M.V := hV ▸ hle
  have hab0 : ∀ v ∈ M1.V, (p : ℤ_[p]) ^ k • s.π (ab v) = M.ab v := fun v hv => by
    rw [← map_smul, hab v hv, hπ v (hle hv)]
  have hon : Function.Surjective s.π := fun a => by
    obtain ⟨act, hP⟩ := Fox.exists_action_pair₄_atEveryPrime M
    obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
    exact ⟨_, (hπ v (hV ▸ hv)).symm⟩
  obtain ⟨j0, hj0⟩ := exists_linearMap_prime_pow_smul_eq (k := k) j fun a => by
    obtain ⟨act, hP⟩ := Fox.exists_action_pair₄_atEveryPrime M1
    obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
    exact ⟨_, (hab0 v hv).trans (hj v hv)⟩
  have hj1 : ∀ v ∈ M1.V, s.π (ab v) = j0 (M1.ab v) := fun v hv =>
    smul_right_injective _ (pow_ne_zero k (NeZero.ne (p : ℤ_[p]))) (((hab0 v hv).trans (hj v hv)).trans (hj0 _).symm)
  have hβ0 := scaledLatticePoint_beta_atEveryPrime hM0 z hle0 hab0
  have hβ1 : ∀ a, (scaledLatticeModulePointAtEveryPrime hM0 z hle0 hab0).β (j0 a) = z.β (j a) := fun a => by rw [hβ0, hj0]
  have e1 : Module.finrank z.G.CC (KK (fun a => z.β (j a)) (M1.T.map (onS z.G.io fun a => z.β (j a)))
      (fun r => M1.ab (M1.b r)) y) = (scaledLatticeModulePointAtEveryPrime hM0 z hle0 hab0).m y := by
    rw [← funext hβ1]
    exact kernelClassesInvariant_of_inputs_atEveryPrime p hEx hFun hInd hO hC X (scaledLatticeModuleAtEveryPrime hM0) M1 (scaledLatticeModulePointAtEveryPrime hM0 z hle0 hab0) 0 j0
      (fun v => ⟨fun hv => ⟨hv, fun i => by simp⟩, fun hv => hv.1⟩) hj1 y
  rw [e1]
  obtain ⟨Ξ, x1, x2, x3⟩ := Ind.fib_card k s.π hon
  obtain ⟨c, hc, hc'⟩ := (hC X M z).2.1
  obtain ⟨-, ⟨C, hC0⟩, -⟩ := hS X M MA z zA s
  obtain ⟨-, ⟨C1, hC1⟩, -⟩ := hS X _ _ _ _ (scaledDepthZeroStepAtEveryPrime s hM hM0 hle hle0 hab hab0)
  have hp : (0 : ℝ) < c * (p : ℝ) ^ (-(k : ℤ)) := mul_pos hc (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
  obtain ⟨μ, ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩⟩ := ((((((st_sep_atEveryPrime hC z s.k).and (st_sep_atEveryPrime hC (scaledLatticeModulePointAtEveryPrime hM0 z hle0 hab0) 0)).and
    (eventually_lt_dist_class_of_not_class_atEveryPrime hC z y)).and (eventually_lt_dist_class_of_not_class_atEveryPrime hC (scaledLatticeModulePointAtEveryPrime hM0 z hle0 hab0) y)).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp))).and self_mem_nhdsWithin).exists
  obtain ⟨N, a1, a2⟩ := ((hC0 μ g6 g1).and (hC1 μ g6 g2)).exists
  obtain ⟨XX, hX⟩ := (hC X MA (s.pt N)).2.2.2.1
  have hβ := scaledLatticePoint_scale_beta_atEveryPrime s hM hle hab N
  have hm : ∀ x, ((scaledLatticeModulePointAtEveryPrime hM zA hle hab).scale (Set.range s.ι) N).m x = (s.pt N).m x := fun x => by
    have := kernelClassesInvariant_of_inputs_atEveryPrime p hEx hFun hInd hO hC X MA (scaledLatticeModuleAtEveryPrime hM) (s.pt N) k ((p : ℤ_[p]) ^ k • LinearMap.id) hk
      (fun v hv => (hab v hv).symm) x
    rw [← this]
    unfold PtAtEveryPrime.m PtAtEveryPrime.K PtAtEveryPrime.T
    rw [funext hβ]
    rfl
  have b1 := sum_multiplicity_near_eq_atEveryPrime hC _ a1 y g3 hX
  have b2 := sum_multiplicity_near_eq_atEveryPrime hC _ a2 y g4 (product_image_represents_classes_atEveryPrime hC (s.pt N) _ _ hβ hm hX x1 x2)
  have b3 := sum_multiplicity_near_scaled_eq_mul_atEveryPrime hC (s.scale N) hon (le_of_lt g6) hc hc' (le_of_lt g5) a1.2.2.1 hX x3 (s.φ y)
  rw [← b2, ← b1]
  refine Eq.trans ?_ b3
  have e2 : (fun a => s.φ ((scaledLatticeModulePointAtEveryPrime hM0 z hle0 hab0).β (s.π a))) = fun a => s.φ (z.β ((p : ℤ_[p]) ^ k • s.π a)) :=
    funext fun a => congrArg s.φ (hβ0 _)
  refine Finset.sum_congr (Finset.ext fun x : zA.G.CC => ?_) fun x _ => hm x
  refine Finset.mem_filter.trans (Iff.trans (and_congr_right fun _ => ?_)
    (@Finset.mem_filter _ _ (_) _ _).symm)
  exact iff_of_eq (congrArg (fun B => IsNearModLattice B μ (s.φ y) x) e2)

end

end AbsoluteGrothendieck.W80.Mu
