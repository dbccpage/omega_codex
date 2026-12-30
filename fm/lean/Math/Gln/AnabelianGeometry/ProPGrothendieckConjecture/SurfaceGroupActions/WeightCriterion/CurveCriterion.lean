import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.CurveCriterionTop
noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix
theorem exists_ov_j_mul {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} (T : BranchedGaloisCover (Qb p) Y.Q) (q : Y.Q) (e : Z.E)
    (h : ∃ τ, T.LiesOverWithActionFixing (Z.pr e) τ (Z.κ e) ∅) : ∃ τ, T.LiesOverWithActionFixing (Z.pr (Z.j q * e)) τ (Z.κ (Z.j q * e)) ∅ := by
  obtain ⟨τ, h1, h2, -⟩ := h
  refine ⟨T.af q * τ, fun c => ?_, fun d z => ?_, fun z hz => absurd hz (Finset.notMem_empty z)⟩
  · change T.af q (τ _) = _
    rw [h1, T.lin.1, map_mul, (Z.inn e q).2, one_mul]
  · change T.af q (τ _) = T.af _ (T.af q (τ z))
    rw [h2, map_mul, kappa_j_eq_conj, MulAut.mul_apply, MulAut.conj_apply]
    change (T.af q * T.af (Z.κ e d)) (τ z) = (T.af _ * T.af q) (τ z)
    rw [← map_mul, ← map_mul, inv_mul_cancel_right]
theorem curveFibreWeights_of_towerActionIsCurve : SystemsCocyclesSecondHomology → SystemActionOnSecondHomology → ExactQuotientAction → ExtensionDictionary → NoStableClassDictionary → TowerActionIsCurve → CurveFibreWeights := by
  rintro - - qu di dn ci p _ Y Z A hA ⟨T, hT⟩
  obtain ⟨A₁, -, l1, l2, g1, g2⟩ := exists_le_forall_germActsThrough hA _ (hT.2 ∅) (exists_ov_j_mul T)
  obtain ⟨Z₁, x1, a1, b1⟩ := qu p Y Z A₁ l1
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_ker_pr_rangeRestrict x1
  have hc := ci p Y Z₁ φ x1 hφ T (on_of_germActsThrough (germActsThrough_trans b1.2 g2) hT)
    fun e => forall_mem_rel_of_action_le b1 (fun s κ => ∃ τ, T.LiesOverWithActionFixing s τ κ ∅) l2 e trivial
  obtain ⟨w1, n1, h1⟩ := (complete_curve_criterion_top di dn x1).2 hc
  have w : Z.HasWeightsZeroOne₂ A := we_of_germActsThrough (germActsThrough_trans g1 a1.2) w1
  have n : Z.HasNoStableCyclicClass A := ns_of_germActsThrough (germActsThrough_trans b1.2 g2) n1
  have h : Z.HoldsNearOne A Z.H2 := near_second_homology_of_germActsThrough (germActsThrough_trans g1 a1.2) ⟨⊤, fun e _ _ => h1 e⟩
  obtain ⟨Z', x, a, b⟩ := qu p Y Z A hA
  have h' := ((complete_curve_criterion_top di dn x).2 ((complete_curve_criterion_top di dn x).1 ⟨we_of_germActsThrough b.2 w, near_second_homology_of_germActsThrough b.2 h, ns_of_germActsThrough a.2 n⟩)).2.2
  exact ⟨w, n, forall_h2_of_le a fun e _ => h' e⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
