import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.GradedMatrixComparison.HolomorphicFamilyRing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.Projectors.LineFamilies
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.DirectSumDecomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.MultiplicationMatrices.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.MultiplicationMatrices.Generation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigenvaluePerturbation.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigenvaluePerturbation.RankInequality

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.GradedMatrixComparison
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.SplittingComparison Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.W72.U
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint ConvergesOnOpenPolydisc₂ res)
variable (p : ℕ) [Fact p.Prime]

theorem cm_main : ClosedSurfaceClasses.Cmp_Cut p := by
  intro h R f n act N U T δ ρ lam H CC _ _ _ _ _ io β0 ζ F0 T0 x0 w0 L hβ0 hζ hG0 hE0 hLw μ hμ
  classical
  have hF : FunAuxiliaryStatement p := W71.Fn.fn_fun
  have hGen := Mult.gen_main p hF W71.Fn.fn_ind
  have hMultiplicativeFiniteDegreeProd := Mult.mult_main p hF hGen
  have hio := hβ0.1
  have hL0 := hβ0.2.1
  obtain ⟨r, hr0, hr, ha, m, ξ, hs0⟩ := (hGen CC io h β0 hio hL0).1 μ⁻¹
  have hrμ : r⁻¹ ≤ μ := inv_le_of_inv_le₀ hμ hr0
  obtain ⟨eS, heS, hSys⟩ := cs_sys hr hs0
  obtain ⟨i0, h0⟩ : ∃ i0, β0 (Pi.single i0 1) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hβ0.2.2.1 (funext fun a => by rw [hL0 a]; simp [hc])
  have h0' := norm_pos_iff.2 h0
  obtain ⟨η0, p0, p1, p2, p3⟩ : ∃ η0 : ℝ, 0 < η0 ∧ η0 ≤ eS ∧ η0 ≤ μ ∧ η0 < ‖β0 (Pi.single i0 1)‖ :=
    ⟨min (min eS μ) (‖β0 (Pi.single i0 1)‖ / 2), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans_lt (half_lt_self h0')⟩
  let I : Type := {β : (Fin h → ℤ_[p]) → CC // IsNonzeroWeightOneForm io N β ∧ ∀ a, ‖β a - β0 a‖ ≤ η0}
  let t0 : I := ⟨β0, hβ0, fun a => by simpa using p0.le⟩
  let l : Filter I := Filter.comap (fun t i => t.1 (Pi.single i 1)) (𝓝 fun i => β0 (Pi.single i 1))
  have hL : ∀ t : I, Lin io t.1 := fun t => t.2.1.2.1
  have hs : ∀ t : I, Sys t.1 r ξ := fun t => hSys _ fun a => (t.2.2 a).trans p1
  have hβ : ∀ η : ℝ, 0 < η → ∀ᶠ t in l, ∀ a, ‖t.1 a - t0.1 a‖ ≤ η := fun η hη => by
    filter_upwards [preimage_mem_comap (Metric.closedBall_mem_nhds _ hη)] with t ht
    refine cs_diff hio hL0 (hL t) hη.le fun i => ?_
    rw [← dist_eq_norm]
    exact (dist_pi_le_iff hη.le).1 ht i
  have hc : ∀ a, Tendsto (fun t : I => t.1 a) l (𝓝 (t0.1 a)) := fun a => Metric.tendsto_nhds.2 fun ε hε =>
    (hβ (ε / 2) (half_pos hε)).mono fun t ht => by
      rw [dist_eq_norm]; exact (ht a).trans_lt (half_lt_self hε)
  have kS : ∀ g, ConvergesOnOpenPolydisc₂ p g → (fun t : I => onS io t.1 g) ∈
      cmK hF hio hL (cmT (fun t i => t.1 (ξ i)) (cmW l t0 hr)) := fun g hg =>
    (mem_holomorphicFamilies_iff hF hio hL).2 ⟨restriction_mem_normalFormFamilies hF hGen hMultiplicativeFiniteDegreeProd hio hL hr ha hs hβ hg,
      fun t => ((hF CC io h t.1 hio (hL t)).2.2.2.2.2.2.2.2.2 g hg).1⟩
  obtain ⟨T', e, k1, k2⟩ := IsGradedKernelProjector.graded_matrix_family_of_lines H hζ (fun t : I => t.1) (fun t => t.2.1) i0 (fun t ht => by
      have := t.2.2 (Pi.single i0 1)
      rw [ht, zero_sub, norm_neg] at this
      exact absurd p3 (not_lt.2 this))
    (cmK hF hio hL (cmT (fun t i => t.1 (ξ i)) (cmV l t0 hr))) (fun g hg => ((mem_holomorphicFamilies_iff hF hio hL).1 hg).2)
    (fun g hg => (mem_holomorphicFamilies_iff hF hio hL).2 ⟨normalFormFamilies_mono (S := cmW l t0 hr) (fun _ hg => hg.1) ((mem_holomorphicFamilies_iff hF hio hL).1 (kS g hg)).1,
      ((mem_holomorphicFamilies_iff hF hio hL).1 (kS g hg)).2⟩)
    ((mem_holomorphicFamilies_iff hF hio hL).2 ⟨mem_normalFormFamilies_of_mem (const_X_mem_continuousFamilies hr), fun t => holomorphic_X_on_line hF hio (hL t)⟩)
    (fun a => (mem_holomorphicFamilies_iff hF hio hL).2 ⟨mem_normalFormFamilies_of_mem (C_mem_continuousFamilies hr (hc a)), fun t => hol_C (hL t) _⟩)
    (fun a h1 => (mem_holomorphicFamilies_iff hF hio hL).2 ⟨mem_normalFormFamilies_of_mem (C_mem_continuousFamilies hr (c := fun t : I => (t.1 a)⁻¹) ((hc a).inv₀ (h1 t0))),
      fun t => hol_C (hL t) _⟩)
    (fun g hg => (mem_holomorphicFamilies_iff hF hio hL).2 ⟨derivative_mem_normalFormFamilies hr (fun a => hc _) ((mem_holomorphicFamilies_iff hF hio hL).1 hg).1, fun t =>
      (hol_add_mul_derivative hF hio (hL t) (((mem_holomorphicFamilies_iff hF hio hL).1 hg).2 t) (((mem_holomorphicFamilies_iff hF hio hL).1 hg).2 t)).2.2⟩)
    (fun g hg hX => (mem_holomorphicFamilies_iff hF hio hL).2 ⟨mem_normalFormFamilies_of_holomorphic_of_X_mul hF hio hL hGen hr ha hs hg ((mem_holomorphicFamilies_iff hF hio hL).1 hX).1, hg⟩)
  have k3 := cm_const hF hio hL hGen hr ha hs (T := fun t : I => T.map (res p io t.1 ζ))
    (fun i j => kS _ (OpenSubgroupModule.GaussPointLeaf.shift_H hζ fun r hr => H.T_hol r hr i j)) k1 fun t => (k2 t).val
  obtain ⟨y0, v0, sp0, q0⟩ := cm_pt hF hio hL0 (k2 t0) (IsGradedKernelProjector.dL_dotProduct_wL_eq_zero io β0 hζ H) hG0 hE0
  have near := cm_near hF hGen Core.core_main Core.rank_main hio hL hr ha hμ hrμ hs hβ k3 L sp0
  obtain ⟨η, hη, hn⟩ := Metric.eventually_nhds_iff.1 (eventually_comap.1 near)
  refine ⟨min η0 (η / 2), by positivity, fun β1 hβ1 hb F1 T1 x1 w1 hG1 hE1 y => ?_⟩
  let t : I := ⟨β1, hβ1, cs_diff hio hL0 hβ1.2.1 p0.le fun i => (hb i).trans (min_le_left _ _)⟩
  obtain ⟨y1, v1, sp1, q1⟩ := cm_pt hF hio hβ1.2.1 (k2 t) (IsGradedKernelProjector.dL_dotProduct_wL_eq_zero io β1 hζ H) hG1 hE1
  obtain ⟨c1, c2⟩ := hn (y := fun i => β1 (Pi.single i 1)) ((dist_pi_lt_iff hη).2 fun i => by
    rw [dist_eq_norm]; exact ((hb i).trans (min_le_right _ _)).trans_lt (half_lt_self hη)) t rfl y1 v1 sp1 y
  have inv : ∀ s : I, ∀ z z', Eqv s.1 z z' → IsNearModLattice β0 μ y z → IsNearModLattice β0 μ y z' := by
    rintro s z _ ⟨a, rfl⟩
    exact (cs_nr hL0 p2 s.2.2 y z (z + s.1 a) 0 (-a) (by
      simp [lin_zero_eq_zero hL0, lin_map_neg (hL s), hμ.le])).1
  obtain ⟨a0, b0⟩ := q0 (IsNearModLattice β0 μ y) (inv t0)
  obtain ⟨a1, b1⟩ := q1 (IsNearModLattice β0 μ y) (inv t)
  refine ⟨by convert a1.trans (c1.trans a0.symm), fun hζ1 hker => ?_⟩
  have hd : ∀ s : I, ∀ r, PowerSeries.constantCoeff (dL io s.1 ζ δ r) = 0 := fun s r => by
    have := (hF CC io h s.1 hio (hL s)).2.2.2.2.2.2.2.2.1 (δ r)
    rw [dL, TransportRankOne.res, hζ1, TransportRankOne.Res.shift_one_eq_self, OpenSubgroupModule.GaussPointLeaf.iA_eq_zA, show onS io s.1 (AbsoluteGrothendieck.T0.zA p (th p (δ r))) = _ from this,
      map_sub, constantCoeff_es₃, map_one, sub_self]
  have hw : ∀ k, ev0 (cuspVectorOnLine io β1 ζ ρ k) = ev0 (cuspVectorOnLine io β0 ζ ρ k) := fun k => funext fun r => by
    simp only [ev0, cuspVectorOnLine, TransportRankOne.res, W71.Sn.onS_const]
  have hw' : (fun k => ev0 (cuspVectorOnLine io β1 ζ ρ k)) = fun k => ev0 (cuspVectorOnLine io β0 ζ ρ k) := funext hw
  have d0 := b0 L (hd t0) hLw hker
  have d1 := b1 L (hd t) (fun k => (congrArg (L *ᵥ ·) (hw k)).trans (hLw k)) fun u hu => by
    show u ∈ Submodule.span CC (Set.range fun k => ev0 (cuspVectorOnLine io β1 ζ ρ k))
    rw [hw']; exact hker u hu
  exact d0.le.trans (c2.trans d1.ge)

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.GradedMatrixComparison
