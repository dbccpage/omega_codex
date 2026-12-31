import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.EqualKernels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Places.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower
theorem n0c_main (qe : CharacterDiscOfFreeGroup) (qc : AnalyticAlgebraDomainProperties) (ga : GaloisActionAndLayers) (gz : FourZerosIndependent) (lkg : LKg) (cq : KernelValuesFinrank) (dq : ProperPointwiseDichotomy) (pq : RankTwoKernelComparison) (tj : MapOfPreservedKernels) (av2 : AutomorphismSubgroupStatement) (eqp : EQ') (ny : NonabelianSubgroupLayer) (m5 : M5) (mg : GoodLayerNormalisedGroup)
    {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (Y : ClosedProPSurfaceGroup p) (S : NodalCurveWithGroup p Y.Q Y.g) (A : Cu X Y.Q) (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] (A₀ : Cu X P) (A₁ : Cu X Y.Q) (φ : P →* Y.Q)
    (tg : A.IsProPGroupOfCurve₂) (tg₀ : A₀.IsProPGroupOfCurve₂) (cm : A₁.IsComposedWith A₀ φ) (cφ : Continuous φ) (na₁ : A₁.CurveMapAuxCondition) (nc : ∀ V, ¬ A.IsCuspPlace V) (N) (pa : A.IsIntertwinedPairGroup A₀ φ N)
    (inf : MulAut.conj.range.relIndex (N.map (MonoidHom.snd _ _)) = 0) : ∃ θ, A₁.Im A θ := by
  have hp := Y.odd
  have na := curveMapAuxCondition_transfer tg na₁
  have ct : ∀ n ∈ N.map (MonoidHom.snd (MulAut P) (MulAut Y.Q)), Continuous n := by
    rintro _ ⟨n, hn, rfl⟩
    exact (pa.2.1 n hn).2.1
  have nm : ∀ O : OpenSubgroup Y.Q, A.AutomorphismSubgroupCondition₂ O.toSubgroup (N.map (MonoidHom.snd _ _)) := fun O => by
    obtain ⟨M, C, k, g, -⟩ := id tg₀
    obtain ⟨_, _, -⟩ := existsUnramifiedContinuousMap_holds p X hp M C P k g
    obtain ⟨S, f, h⟩ := pa.2.2 O
    obtain ⟨S', f', h'⟩ := ((ga p X hp P A₀ tg₀).2.2.1 ⊤).1
    refine ⟨S ∪ S', f.union f', fun s hs κ g => ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨κ₀, g₀, -⟩ := h' s (Fx_le_Fx_of_subset Set.subset_union_right hs)
    obtain ⟨q, hq, m⟩ := h s (Fx_le_Fx_of_subset Set.subset_union_left hs) κ₀ κ g₀ g n hn
    exact ⟨q, hq, _, m, rfl⟩
  have sy := fun O : OpenSubgroup Y.Q => (systemsCocyclesSecondHomology_holds p Y O).1 O.isOpen
  obtain ⟨K, gz⟩ := gz p X Y S A tg nc
  have ky : ∀ O : OpenSubgroup Y.Q, O ≤ K → SubgroupLayerCondition O.toSubgroup → CurveLayerCondition A O.toSubgroup := fun O le ch =>
    let ⟨h, x, sx⟩ := sy O
    lkg p X hp _ A ⟨O, ⟨fun u m g => (ch (MulAut.conj g) ((continuous_const.mul continuous_id).mul continuous_const) u).2 m⟩⟩ tg (gz O le h x sx ch)
  by_cases H : ∀ U : OpenSubgroup Y.Q, ∃ O : OpenSubgroup Y.Q, O ≤ U ∧ SubgroupLayerCondition O.toSubgroup ∧ ¬ A.Bad O.toSubgroup ∧ ∀ n ∈ N.map (MonoidHom.snd _ _), IsTrivialOnHoms p O.toSubgroup n → ActsByScalars p O.toSubgroup n
  · refine (av2 p X hp _ A tg na _ (fun n hn => ⟨ct n hn, fun A' c => tj p X hp _ A _ A A' n.toMonoidHom tg tg c (ct n hn) ?_ (exists_deeper_layer_rank_one_kernel_le S qe qc cq pq tg na nc fun U => ?_)⟩) inf).elim
    · obtain ⟨s, hs, s', hs', ne⟩ := na
      refine ⟨s, c.2.2.1 ▸ hs, s', c.2.2.1 ▸ hs', fun e => ne (n.injective ?_)⟩
      rw [c.2.2.2] at e
      rw [map_mul, map_mul]
      exact e
    · obtain ⟨O, le, ch, b, u⟩ := H (U ⊓ K)
      obtain ⟨h, x, sx⟩ := sy O
      exact ⟨O, fun u hu => (le hu).1, ch, mg p Y S O h x sx ch X A tg nc (ky O (fun u hu => (le hu).2) ch) b _ ct (nm O) u n hn A' c⟩
  obtain ⟨U₀, H⟩ := not_forall.1 H
  obtain ⟨L, ny⟩ := ny p Y S φ.range (by
    obtain ⟨s, -, s', -, ne⟩ := na₁
    rw [cm.2.2.2] at ne
    exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, ne⟩)
  refine tj p X hp _ A P A₀ A₁ φ tg tg₀ cm cφ na₁ (exists_deeper_layer_rank_one_kernel_le S qe qc cq pq tg na nc fun U => ?_)
  obtain ⟨O, le, ch, b⟩ := eqp p X Y S A tg nc (U ⊓ U₀ ⊓ K ⊓ L)
  obtain ⟨h, x, sx⟩ := sy O
  refine ⟨O, fun u hu => (le hu).1.1.1, ch, ?_⟩
  obtain ⟨i⟩ : Nonempty (Ix h) := let ⟨_, _, c⟩ := sx.2; ⟨.inl ⟨0, zero_lt_two.trans_le c.1⟩⟩
  obtain ⟨r, e, en⟩ := exists_enumeratesComplementOfPair i
  obtain ⟨δ, d1, d2, d3⟩ := holdsOffThinTorsionSet_and₂ (qc p Y S O h x sx ch).1 ((dq p Y S O h x sx ch X A tg nc (ky O (fun u hu => (le hu).1.2) ch) r i e (trivialOnHomsSubgroup₂ (p := p) ch _ ct) en (fun n h => h.1)
    (normalizes_trivialOnHomsSubgroup ch ct (nm O))).resolve_left fun h => H ⟨O, fun u hu => (le hu).1.1.2, ch, b, fun n a b => h n ⟨b, a⟩⟩) (ny O (fun u hu => (le hu).2) ch)
  refine ⟨δ, d1, d2, fun ζ tr d => ?_⟩
  obtain ⟨sn, c, _, ⟨u, rfl⟩, nz⟩ := d3 ζ tr d
  refine m5 p Y S O h x sx ch X A tg nc P A₀ A₁ φ N r i e ζ tg₀ cm pa en tr ?_ ⟨c, u, nz⟩
  convert sn using 1
  exact Set.ext fun n => and_congr_right fun _ => ⟨fun ⟨m, h⟩ => ⟨_, h, rfl⟩, fun ⟨m, h, e⟩ => ⟨m.1, e ▸ h⟩⟩
theorem n0c_of (hB : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) (gz : ProPGrothendieck.HyperbolicCurves.FourZerosIndependent) (lkg : ProPGrothendieck.HyperbolicCurves.LKg) (cq : ProPGrothendieck.HyperbolicCurves.KernelValuesFinrank) (dq : ProPGrothendieck.HyperbolicCurves.ProperPointwiseDichotomy) (pq : ProPGrothendieck.HyperbolicCurves.RankTwoKernelComparison) (tj : ProPGrothendieck.HyperbolicCurves.MapOfPreservedKernels)
    (av2 : ProPGrothendieck.HyperbolicCurves.AutomorphismSubgroupStatement) (eqp : ProPGrothendieck.HyperbolicCurves.EQ') (ny : ProPGrothendieck.HyperbolicCurves.NonabelianSubgroupLayer) (m5 : ProPGrothendieck.HyperbolicCurves.M5) (mg : ProPGrothendieck.HyperbolicCurves.GoodLayerNormalisedGroup) : ProPGrothendieck.HyperbolicCurves.N0c := by
  intro p _ X hp Q _ _ _ _ _ _ A P _ _ _ _ A₀ A₁ φ tg tg₀ cm cφ na nc N pa inf
  obtain ⟨g, a, b, hQ, s, ⟨S⟩⟩ := isProPSurfaceGroup_of_complete_curve hp tg (curveMapAuxCondition_transfer tg na) nc
  exact n0c_main hB.1 hB.2.2.2.1 hB.2.2.2.2.2.2.1 gz lkg cq dq pq tj av2 eqp ny m5 mg { Q := Q, g := g, a := a, b := b, odd := hp, pro := hQ, sf := s } S A P A₀ A₁ φ tg tg₀ cm cφ na nc N pa inf
end ProPGrothendieck.HyperbolicCurves
