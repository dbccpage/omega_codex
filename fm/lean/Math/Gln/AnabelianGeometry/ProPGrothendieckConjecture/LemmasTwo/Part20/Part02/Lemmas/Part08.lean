import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.Image

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology IntermediateField
open scoped Pointwise
theorem marked_level_lemma_one_holds : DPc := by
  intro p hp X p2 D c0 ⟨H, oH, nH, ⟨e, iH⟩, a, ma, b, mb, nab⟩
  obtain ⟨T, f, j, t, t1, t2⟩ := D.lv
  lift T to Finset X.Ω using f
  have al := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem (trdeg_ambient_eq_one (K := Qb p)) (adjoin (Qb p) (T : Set X.Ω)) (subset_adjoin _ _ t1) fun a => t2 (isAlgebraic_Qb_iff_mem_Cs.2 (isAlgebraic_iff_mem_Cs.1 a))).2
  have cv := isCurve_adjoin_of_transcendental X.dim T (Set.empty_subset _) t1 t2
  have j' := (range_adjoin_eq_Fx_union_Cs (K := Qb p) (T : Set X.Ω)).trans j.symm
  have n' : ∀ g, D.NormalisesGroupAndCusps (restrictScalarsToAut (adjoin (Qb p) (T : Set X.Ω)) g) := fun g => geometric_le_curveStabilizer D (j.ge (mem_Fx_iff_forall_apply_eq.2 fun x m => m.elim (fun m => g.commutes ⟨x, subset_adjoin _ _ m⟩) fun m => by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible (isAlgebraic_Qb_iff_mem_Cs.2 m).isIntegral))
    exact g.commutes (algebraMap (Qb p) _ c)))
  have dk := unramified_kernel_le_comap_of_relIndex_prime_pow j' n' oH nH iH
  rw [show CurvesOverTowers.diC (adjoin (Qb p) (T : Set X.Ω)) D = ∅ by rw [CurvesOverTowers.diC, c0, Set.image_empty]] at dk
  rw [sc_p0] at cv
  generalize adjoin (Qb p) (T : Set X.Ω) = M at *
  obtain ⟨Q, _, _, _, _, k, k1, k2, k3⟩ := mvQ (N := NuS M ∅ {p}) (nuS_normal₂ _) (ProSigmaSurfaceGroups.isClosed_NuS _ _ _)
  have G : IsProPCurveGroup p ∅ k := ⟨cv, k1, k2, k3.trans (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.out)⟩
  obtain ⟨_, _, -⟩ := existsUnramifiedContinuousMap_holds p X p2 _ _ Q k G
  obtain ⟨A, tg, pk, on, -⟩ := exists_curve_model_baseChange existsUnramifiedContinuousMap_holds p2 G
  have nc : ∀ V, ¬ A.IsCuspPlace V := fun V ⟨v, s, m, e, n⟩ => by
    obtain ⟨u, rfl⟩ := on s m
    exact n ((pk u).2.trans (k3.ge (Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 V (Pl_Qb_iff_Pl_padic.2 v) id u ((inertia_iff_restrictScalarsToAutOnGe_smul_eq v u).2 e))))
  obtain ⟨x, rfl⟩ := j'.ge ma
  obtain ⟨y, rfl⟩ := j'.ge mb
  obtain ⟨g, a, b, hQ, s, ⟨S⟩⟩ := isProPSurfaceGroup_of_complete_curve p2 tg (by
    refine ⟨_, (pk x).1, _, (pk y).1, fun o => nab ?_⟩
    rw [(pk x).2, (pk y).2] at o
    have := dk (k3.le (show x * y * x⁻¹ * y⁻¹ ∈ k.ker by simp [MonoidHom.mem_ker, o]))
    simpa using this) nc
  exact ⟨{ Q := Q, g := g, a := a, b := b, odd := p2, pro := hQ, sf := s }, S, A, ⟨tg, nc, Subgroup.ext fun s => ⟨fun m => j'.le (on s m), fun m => (j'.ge m).elim fun u o => o ▸ (pk u).1⟩⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
