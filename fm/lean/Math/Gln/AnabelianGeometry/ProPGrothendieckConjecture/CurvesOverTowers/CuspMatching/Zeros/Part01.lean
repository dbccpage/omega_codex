import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.PointValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Tower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem keptPowerLinesTrivial_holds : KeptPowerLinesTrivial := by
  intro p _ X Y S A tg nc x pk
  by_contra x1
  have hp := Y.odd
  obtain ⟨-, -, -, -, tt, -, ga, we, -⟩ := j_Y
  have y0 := y0_of j_Y vanishingOnSubdisc_holds j_l1 kl_holds
  have g1 := g1_of j_Y
  have y1 := y1_of j_Y vanishingOnSubdisc_holds unramifiedParameter_statement_holds (field_map_lemma_of_lemmas j_Y kernelIsotropy_holds pairingMatrixExists_holds)
  have ax := axSenTateInvariants_holds
  have sy := fun O : OpenSubgroup Y.Q => (systemsCocyclesSecondHomology_holds p Y O).1 O.isOpen
  obtain ⟨K₀, gz⟩ := fourZerosIndependent_holds p X Y S A tg nc
  obtain ⟨O₀, l₀, m0, zl, l0⟩ := (gr_holds p Y x 1).1 x1
  have L : ∀ V : OpenSubgroup Y.Q, ∃ O : OpenSubgroup Y.Q, O ≤ V ∧ SubgroupLayerCondition O.toSubgroup ∧ CurveLayerCondition A O.toSubgroup ∧ ∃ j ≠ 0, IsSeenByHom p O.toSubgroup (x ^ j) ∧ HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ IsProportionalOnHoms p O.toSubgroup (κ (x ^ j)) (x ^ j) := fun V => by
    obtain ⟨O, le, ch⟩ := ((ga p X hp _ A tg).2.2.1 (V ⊓ O₀ ⊓ K₀)).2.1
    obtain ⟨h, z, sx⟩ := sy O
    have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
    obtain ⟨j, j0, -, hj⟩ := O.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite x
    obtain ⟨T, fT, hT⟩ := pk O j ch hj
    exact ⟨O, fun u m => (le m).1.1, ch, formInjectivity_statement_holds p X hp _ A ⟨O, ⟨fun u m g => (ch _ (continuous_mulAut_conj g) u).2 m⟩⟩ tg (gz O (fun u m => (le m).2) h z sx ch), j, j0.ne',
      ⟨hj, l₀, d1_mono (N := O.toSubgroup) (fun u m => (le m).1.2) zl fun _ _ => rfl, hom_pow_ne_zero_of_pow_ne_zero zl (k := 1) (by rwa [pow_one]) (by rwa [pow_one]) j0.ne' (le hj).1.2⟩,
      nearOne_mono (nearOne_inter ((ga p X hp _ A tg).2.2.1 ⊤).1 (R' := (· ∈ X.PointwiseFixingSubgroup T)) ⟨T, fT, fun _ => id⟩) fun s ⟨⟨κ, g, _⟩, m⟩ => ⟨κ, g, hT κ ⟨s, m, trivial, g⟩⟩⟩
  obtain ⟨O, -, ch, ky, j, -, nz, -⟩ := L ⊤
  obtain ⟨h, z, sx⟩ := sy O
  obtain ⟨N₁, k, l, m1, wl, n1⟩ := y0 p Y S O h z sx ch X A tg nc ky _ nz
  rw [← pow_mul] at m1 n1
  have R : ∀ O : OpenSubgroup Y.Q, O ≤ N₁.toOpenSubgroup → A.HasWeight₂ O.toSubgroup 1 l := fun O le =>
    ⟨d1_mono le wl.1 fun _ _ => rfl, nearOne_mono wl.2 fun s a κ g u hu => a κ g u (le hu)⟩
  obtain ⟨K, hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {x}ᶜ) isOpen_compl_singleton (Ne.symm x1)
  obtain ⟨O, le, ch, -, j, j0, nz, H⟩ := L (N₁.toOpenSubgroup ⊓ K.toOpenSubgroup)
  obtain ⟨G, c, gd, zc, bc, c0⟩ := exists_good_form_hom_eq_zero S tg nc tt ga we g1 ax O ch (fun m => hK (a := x) (le m).2 rfl) nz.1 (by group) H (R O fun u hu => (le hu).1) (hom_pow_ne_zero_of_pow_ne_zero wl.1 m1 n1 j0 (le nz.1).1)
  obtain ⟨h, z, sx⟩ := sy O
  obtain ⟨N₂, k, m, m2, zm, bm, n2⟩ := y1 p Y S O h z sx ch X A tg nc _ G c nz gd zc bc c0
  rw [← pow_mul] at m2 n2
  obtain ⟨O, le, ch, -, j, j0, nz, H⟩ := L (N₁.toOpenSubgroup ⊓ N₂.toOpenSubgroup)
  obtain ⟨_, _, e, l', G, li, lw, he, hl, ex⟩ := we p X hp _ A tg ⟨O, ⟨fun u hu q => (ch _ (continuous_mulAut_conj q) u).2 hu⟩⟩
  obtain ⟨⟨a, b⟩, hb, -⟩ := ex m (d1_mono (fun u hu => (le hu).2) zm fun _ _ => rfl)
  obtain rfl : b = 0 := eq_zero_of_sum_eval_eq_zero hp A.mp.rc.1 A.mp.rc.2.1 li (fun i => ((lw _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1) fun V => (bz_eq_sum_ev O he hl hb V).symm.trans (congrFun bm V)
  refine hom_pow_ne_zero_of_pow_ne_zero zm m2 n2 j0 (le nz.1).2 ?_
  simp [hb _ nz.1, fun i => weightZero_eq_zero_of_isProportionalOnHoms tt nz.1 H (he i).1 (R O fun u hu => (le hu).1) (hom_pow_ne_zero_of_pow_ne_zero wl.1 m1 n1 j0 (le nz.1).1)]
end ProPGrothendieck.CurvesOverTowers
