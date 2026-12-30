import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.EqualKernels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.ScalarsOnFormsAndKernel

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
theorem gc_of (hY : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂ ∧ ProPGrothendieck.HyperbolicCurves.KoszulCocycleRows ∧ ProPGrothendieck.HyperbolicCurves.KernelValuesFinrank) (gz : ProPGrothendieck.HyperbolicCurves.FourZerosIndependent) (lkg : ProPGrothendieck.HyperbolicCurves.LKg) (pq : ProPGrothendieck.HyperbolicCurves.RankTwoKernelComparison) (tj : ProPGrothendieck.HyperbolicCurves.MapOfPreservedKernels)
    (av2 : ProPGrothendieck.HyperbolicCurves.AutomorphismSubgroupStatement) (eqp : ProPGrothendieck.HyperbolicCurves.EQ') (mg : ProPGrothendieck.HyperbolicCurves.GoodLayerNormalisedGroup) : ProPGrothendieck.HyperbolicCurves.GoodLayersCofinal₂ := by
  intro p _ X Y S A tg nc N ct nb inf U₀
  obtain ⟨qe, qw, qv, qc, tt, sl, ga, we, -, cq⟩ := hY
  have hp := Y.odd
  have na : A.CurveMapAuxCondition := curve_na_holds ⟨qe, qw, qv, qc, tt, sl, ga, we⟩ S tg
  have nm : ∀ O : Subgroup Y.Q, A.AutomorphismSubgroupCondition₂ O N := fun O => nb.imp fun _ h => ⟨h.1, fun s hs κ g n hn => (h.2 s hs κ g n hn).imp fun _ k => ⟨bot_le (a := O) k.1, k.2⟩⟩
  obtain ⟨K, gz⟩ := gz p X Y S A tg nc
  by_contra H
  refine av2 p X hp _ A tg na _ (fun n hn => ⟨ct n hn, fun A' c => tj p X hp _ A _ A A' n.toMonoidHom tg tg c (ct n hn) ?_ (exists_deeper_layer_rank_one_kernel_le S qe qc cq pq tg na nc fun U => ?_)⟩) inf
  · obtain ⟨s, hs, s', hs', ne⟩ := na
    refine ⟨s, c.2.2.1 ▸ hs, s', c.2.2.1 ▸ hs', fun e => ne (n.injective ?_)⟩
    rw [c.2.2.2] at e
    rw [map_mul, map_mul]
    exact e
  · obtain ⟨O, le, ch, b⟩ := eqp p X Y S A tg nc (U ⊓ U₀ ⊓ K)
    obtain ⟨h, x, sx⟩ := (systemsCocyclesSecondHomology_holds p Y O).1 O.isOpen
    have ky : CurveLayerCondition A O.toSubgroup := lkg p X hp _ A ⟨O, ⟨fun u m g => (ch (MulAut.conj g) ((continuous_const.mul continuous_id).mul continuous_const) u).2 m⟩⟩ tg (gz O (fun u hu => (le hu).2) h x sx ch)
    exact ⟨O, fun u hu => (le hu).1.1, ch, mg p Y S O h x sx ch X A tg nc ky b _ ct (nm O) (fun m hm tv => by_contra fun q => H ⟨O, fun u hu => (le hu).1.2, ch, ky, m, hm, tv, q⟩) n hn A' c⟩
end ProPGrothendieck.HyperbolicCurves
