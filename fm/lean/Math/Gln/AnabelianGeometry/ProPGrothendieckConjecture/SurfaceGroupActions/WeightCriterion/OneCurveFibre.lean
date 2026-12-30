import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix

theorem ns_top_of_ns {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {A : Subgroup Z.E} (h : Z.HasNoStableCyclicClass A) : Z.HasNoStableCyclicClass ⊤ :=
  fun x hx ⟨U, hU⟩ => h x hx ⟨U, fun e _ he => hU e trivial he⟩
theorem nr_of_forall_mem {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {A : Subgroup Z.E} {R : Z.E → Prop} (h : ∀ e ∈ A, R e) : Z.HoldsNearOne A R :=
  ⟨⊤, fun e he _ => h e he⟩
theorem exists_mem_transcendental_se {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} (W : UnramifiedBaseExtension Z) : ∃ t ∈ W.S, Transcendental (Qb p) t := by
  by_contra h
  push Not at h
  refine W.fin.2.2 (le_bot_iff.1 (adjoin_le_iff.2 fun t ht => ?_))
  obtain ⟨a, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (not_not.1 (h t ht))
  exact IntermediateField.algebraMap_mem _ a
theorem we_ns_h2_de_of_n1_lo_cw (n1 : N1) (lo : DecompositionLocalConj) (cw : CurveFibreWeights) : ForAllBaseExtensionNormalForms fun _ _ _ Z W _ o _ _ _ _ _ _ =>
    ∀ V ∈ W.P, o V → Z.HasWeightsZeroOne₂ (W.De V) ∧ Z.HasNoStableCyclicClass (W.De V) ∧ ∀ e ∈ W.De V, Z.H2 e :=
  fun p _ Y Z W K _ _ _ _ _ F D π a b c d e f g V hV o => cw p Y Z _ (lo p Y Z W V hV).1 ((n1 p Y Z W K F D π a b c d e f g).1 V hV o)

theorem lb_F1 : N0 → N1 → N2 → DecompositionLocalConj → CurveFibreWeights → F1 := fun n0 n1 n2 lo cw =>
  n0 (fun _ _ _ _ _ _ _ _ _ o w n _ _ _ _ => o → w ∧ n) fun p _ Y Z W K _ _ _ _ _ F D π a b c d e f g ⟨V, hV, o⟩ =>
    have H := we_ns_h2_de_of_n1_lo_cw n1 lo cw p Y Z W K F D π a b c d e f g V hV o
    ⟨⟨V, hV, (n2 p Y Z W K F D π a b c d e f g V).2 H.1⟩, (n1 p Y Z W K F D π a b c d e f g).2.2.1.2 (ns_top_of_ns H.2.1)⟩

theorem fw_of_weightsSpreadOverPlaces (n0 : N0) (n1 : N1) (n2 : N2) (we : WeightsSpreadOverPlaces) (kw : SurfaceActionCore) : SurfaceActionLimitTower.WeightsNoFiniteOrbitCriterion :=
  n0 (fun _ _ _ _ _ _ _ _ _ _ w n h _ c _ => h → w → n → c) fun p _ Y Z W K _ _ _ _ _ F D π a b c d e f g h ⟨V, hV, w⟩ =>
    kw p Y Z W K F D π a b c d e f g fun V' hV' => ⟨we p Y Z W V hV V' hV' ((n2 p Y Z W K F D π a b c d e f g V).1 w),
      nr_of_forall_mem fun x _ => (n1 p Y Z W K F D π a b c d e f g).2.2.2.1 h x⟩

theorem fo_of_f1_of_fw (f1 : F1) (fw : SurfaceActionLimitTower.WeightsNoFiniteOrbitCriterion) : SurfaceActionLimitTower.OneFibreCriterion := by
  intro p _ K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ _ _ g a b j π h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h o
  have H := f1 p K Ω Q E F D g a b j π h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 o
  exact fw p K Ω Q E F D g a b j π h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h H.1 H.2

theorem fa_of_curveFibreWeights (n0 : N0) (n1 : N1) (lo : DecompositionLocalConj) (cw : CurveFibreWeights) (ev : PlaceValuesAndConjugacy) (pf : BaseCoordinateStatement) (kw : SurfaceActionCore) : SurfaceActionLimitTower.AllFibresCurvesCriterion :=
  n0 (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ c a => a → c) fun p _ Y Z W K _ _ _ _ _ F D π a b c d e f g o => by
    have H := we_ns_h2_de_of_n1_lo_cw n1 lo cw p Y Z W K F D π a b c d e f g
    obtain ⟨t, ht, tt⟩ := exists_mem_transcendental_se W
    obtain ⟨B, hB, hP⟩ := pf p Y Z W t (subset_adjoin _ _ ht) tt
    obtain ⟨z, hz⟩ := hB.infinite_compl.nonempty
    obtain ⟨V, hV⟩ := (((ev p W.X Y.odd).2 t tt).2.1 z).1
    have hV := (hP V (PP_mono (Set.singleton_subset_iff.2 hz) hV)).1
    exact kw p Y Z W K F D π a b c d e f g (fun V hV => ⟨(H V hV (o V hV)).1, nr_of_forall_mem (H V hV (o V hV)).2.2⟩)
      ((n1 p Y Z W K F D π a b c d e f g).2.2.1.2 (ns_top_of_ns (H V hV (o V hV)).2.1))

theorem lb_FD (n0 : N0) (n1 : N1) (lo : DecompositionLocalConj) (cw : CurveFibreWeights) (we : WeightsSpreadOverPlaces) (kw : SurfaceActionCore) (hd : CyclotomicHomologyOfDense) : SurfaceActionLimitTower.DenseFibresCriterion :=
  n0 (fun _ _ _ _ _ _ _ _ d _ _ _ _ _ c _ => d → c) fun p _ Y Z W K _ _ _ _ _ F D π a b c d e f g o => by
    have H := we_ns_h2_de_of_n1_lo_cw n1 lo cw p Y Z W K F D π a b c d e f g
    have N := n1 p Y Z W K F D π a b c d e f g
    have o := N.2.1 o
    obtain ⟨t, ht, tt⟩ := exists_mem_transcendental_se W
    obtain ⟨V, hV, oV, -⟩ := o t (subset_adjoin _ _ ht) tt 1 one_pos
    refine kw p Y Z W K F D π a b c d e f g (fun V' hV' => ⟨we p Y Z W V hV V' hV' (H V hV oV).1, hd p Y Z W ?_ V' hV'⟩)
      (N.2.2.1.2 (ns_top_of_ns (H V hV oV).2.1))
    intro x hx tx ε hε
    obtain ⟨U, hU, oU, r⟩ := o x hx tx ε hε
    exact ⟨U, hU, (H U hU oU).2.2, r⟩

theorem fw_fo_fa_fd_of_n0_n1_n2_lo_cw_we_f1_ev_kw : N0 → N1 → N2 → DecompositionLocalConj → CurveFibreWeights → WeightsSpreadOverPlaces → F1 → PlaceValuesAndConjugacy → BaseCoordinateStatement → SurfaceActionCore → SurfaceActionLimitTower.WeightsNoFiniteOrbitCriterion ∧ SurfaceActionLimitTower.OneFibreCriterion ∧ SurfaceActionLimitTower.AllFibresCurvesCriterion ∧ (CyclotomicHomologyOfDense → SurfaceActionLimitTower.DenseFibresCriterion) :=
  fun n0 n1 n2 lo cw we f1 ev pf kw => ⟨fw_of_weightsSpreadOverPlaces n0 n1 n2 we kw, fo_of_f1_of_fw f1 (fw_of_weightsSpreadOverPlaces n0 n1 n2 we kw), fa_of_curveFibreWeights n0 n1 lo cw ev pf kw, lb_FD n0 n1 lo cw we kw⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
